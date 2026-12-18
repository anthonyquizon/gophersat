package solver

import (
	"fmt"
	"math"
	"sort"
	"strings"
)

type clauseRef = uint32

const (
	nullRef        clauseRef = 0
	binConflictRef clauseRef = 1 // 5-word scratch slot: [1]=hdr, [2]=act, [3]=2, [4]=lit0, [5]=lit1
	firstClauseRef clauseRef = 6
	binRefMask     clauseRef = 1 << 31
	pbRefMask      clauseRef = 1 << 30
	refMask        clauseRef = pbRefMask - 1
)

type watcher struct {
	other Lit       // Another lit from the clause
	ref   clauseRef // Offset into watcherList.arena
}

// A watcherList is a structure used to store clauses and propagate unit literals efficiently.
type watcherList struct {
	nbMax        int         // Max # of learned clauses at current moment
	idxReduce    int         // # of calls to reduce + 1
	wlistBin     [][]Lit     // For each literal, a list of other literals in binary clauses where its negation appears
	wlist        [][]watcher // For each literal, a list of non-binary clauses where its negation appears at position 0 or 1
	wlistPb      [][]*Clause // For each literal, a list of PB or cardinality constraints.
	wlistCardAMO [][]*Clause // For each literal, a list of cardinality constraints where card = length - 1, meaning any false literal propagates all others.
	origClauses  []*Clause   // All the problem clauses (for PBString).
	learned      []clauseRef // Local learned clauses (LBD > 6) in arena.
	learnedTier2 []clauseRef // Tier 2 learned clauses (3 <= LBD <= 6) in arena.
	learnedCore  []clauseRef // Core learned clauses (LBD <= 2) in arena (never deleted).
	nbBinLearned int         // Number of inline binary learned clauses (never deleted).
	learnedPB    []*Clause   // Learned PB clauses (CuttingPlanes mode).
	pbClauses    []*Clause   // PB/Card clauses indexed by (ref & refMask) when ref&pbRefMask != 0.
	arena        []uint32    // Flat clause arena: [hdr, activityBits, len, lit0, lit1, ...]
	arenaScratch []uint32    // Scratch buffer for arena compaction.
	deadWords    int         // Number of words belonging to deleted clauses in arena.
	hasPb        bool        // True if any PB or general cardinality constraint has been watched
	hasCardAMO   bool        // True if any AMO cardinality constraint has been watched
}

// initWatcherList makes a new watcherList for the solver.
func (s *Solver) initWatcherList(clauses []*Clause) {
	nbMax := initNbMaxClauses
	newClauses := make([]*Clause, len(clauses))
	copy(newClauses, clauses)
	// Estimate initial arena capacity from clauses
	arenaCap := int(firstClauseRef) + len(clauses)*6
	arena := make([]uint32, firstClauseRef, arenaCap)
	arena[binConflictRef+2] = 2
	s.wl = watcherList{
		nbMax:        nbMax,
		idxReduce:    1,
		wlistBin:     make([][]Lit, s.nbVars*2),
		wlist:        make([][]watcher, s.nbVars*2),
		wlistPb:      make([][]*Clause, s.nbVars*2),
		wlistCardAMO: make([][]*Clause, s.nbVars*2),
		origClauses:  newClauses,
		arena:        arena,
	}
	for _, c := range clauses {
		s.watchClause(c)
	}
}

// Should be called when new vars are added to the problem (see Solver.newVar)
func (s *Solver) addVarWatcherList(v Var) {
	cnfVar := int(v.Int())
	for i := s.nbVars; i < cnfVar; i++ {
		s.wl.wlistBin = append(s.wl.wlistBin, nil, nil)
		s.wl.wlist = append(s.wl.wlist, nil, nil)
		s.wl.wlistPb = append(s.wl.wlistPb, nil, nil)
		s.wl.wlistCardAMO = append(s.wl.wlistCardAMO, nil, nil)
	}
}

// appendClause appends the clause without checking whether the clause is already satisfiable, unit, or unsatisfiable.
// To perform those checks, call s.AppendClause.
// clause is supposed to be a problem clause, not a learned one.
func (s *Solver) appendClause(clause *Clause) clauseRef {
	s.wl.origClauses = append(s.wl.origClauses, clause)
	// log.Printf("appending (and watching) %s", clause.PBString())
	return s.watchClause(clause)
}

// bumpNbMax increases the max nb of clauses used.
// It is typically called after a restart.
func (s *Solver) bumpNbMax() {
	s.wl.nbMax += incrNbMaxClauses
}

// postponeNbMax increases the max nb of clauses used.
// It is typically called when too many good clauses were learned and a cleaning was expected.
func (s *Solver) postponeNbMax() {
	s.wl.nbMax += incrPostponeNbMax
}

// Utilities for sorting learned clauseRefs according to LBD and activities.
func (wl *watcherList) Len() int      { return len(wl.learned) }
func (wl *watcherList) Swap(i, j int) { wl.learned[i], wl.learned[j] = wl.learned[j], wl.learned[i] }

func (wl *watcherList) Less(i, j int) bool {
	ri := wl.learned[i]
	rj := wl.learned[j]
	lbdI := wl.arena[ri] & lbdMask
	lbdJ := wl.arena[rj] & lbdMask
	// Sort by lbd, break ties by activity
	return lbdI > lbdJ || (lbdI == lbdJ && math.Float32frombits(wl.arena[ri+1]) < math.Float32frombits(wl.arena[rj+1]))
}

func (wl *watcherList) allocClause(lits []Lit, learned bool) clauseRef {
	ref := clauseRef(len(wl.arena))
	var hdr uint32
	if learned {
		hdr = learnedMask
	}
	wl.arena = append(wl.arena, hdr, 0, uint32(len(lits)))
	for _, l := range lits {
		wl.arena = append(wl.arena, uint32(l))
	}
	return ref
}

func (s *Solver) lockRef(ref clauseRef) {
	if ref >= firstClauseRef && ref&(binRefMask|pbRefMask) == 0 {
		s.wl.arena[ref] |= lockedMask
	} else if ref&pbRefMask != 0 {
		s.wl.pbClauses[ref&refMask].lock()
	}
}

func (s *Solver) unlockRef(ref clauseRef) {
	if ref >= firstClauseRef && ref&(binRefMask|pbRefMask) == 0 {
		s.wl.arena[ref] &^= lockedMask
	} else if ref&pbRefMask != 0 {
		s.wl.pbClauses[ref&refMask].unlock()
	}
}

func (s *Solver) refString(ref clauseRef) string {
	arena := s.wl.arena
	sz := arena[ref+2]
	parts := make([]string, sz+1)
	for i := range sz {
		parts[i] = fmt.Sprintf("%d", Lit(arena[ref+3+i]).Int())
	}
	parts[sz] = "0"
	return strings.Join(parts, " ")
}

func (s *Solver) watchBinary(a, b Lit) {
	s.wl.wlistBin[a.Negation()] = append(s.wl.wlistBin[a.Negation()], b)
	s.wl.wlistBin[b.Negation()] = append(s.wl.wlistBin[b.Negation()], a)
}

// Watches the provided clause and returns its clauseRef (nullRef for binary clauses).
func (s *Solver) watchClause(c *Clause) clauseRef {
	if c.PseudoBoolean() {
		ref := pbRefMask | clauseRef(len(s.wl.pbClauses))
		c.ref = ref
		s.wl.pbClauses = append(s.wl.pbClauses, c)
		s.watchPB(c)
		return ref
	} else if card := c.Cardinality(); card > 1 {
		ref := pbRefMask | clauseRef(len(s.wl.pbClauses))
		c.ref = ref
		s.wl.pbClauses = append(s.wl.pbClauses, c)
		if card == c.Len()+1 {
			s.watchCardAMO(c, card)
		} else {
			s.wl.hasPb = true
			// log.Printf("watching cardinality %s", c.PBString())
			for i := 0; i < c.Cardinality()+1; i++ {
				lit := c.Get(i)
				neg := lit.Negation()
				s.wl.wlistPb[neg] = append(s.wl.wlistPb[neg], c)
			}
		}
		return ref
	} else if c.Len() == 2 {
		// log.Printf("watching binary %s", c.PBString())
		s.watchBinary(c.First(), c.Second())
		return nullRef
	} else { // Regular, propositional clause
		// log.Printf("watching regular %s", c.PBString())
		ref := s.wl.allocClause(c.lits, c.Learned())
		first := c.First()
		second := c.Second()
		neg0 := first.Negation()
		neg1 := second.Negation()
		s.wl.wlist[neg0] = append(s.wl.wlist[neg0], watcher{other: second, ref: ref})
		s.wl.wlist[neg1] = append(s.wl.wlist[neg1], watcher{other: first, ref: ref})
		return ref
	}
}

func (s *Solver) watchPB(c *Clause) {
	s.wl.hasPb = true
	// log.Printf("watching PB %s", c.PBString())
	goal := c.Weight(0) + c.Cardinality() // We'll keep watching vars until the max weight at least reaches this value
	sum := 0
	i := 0
	// log.Printf("goal is %d", goal)
	for sum < goal && i < c.Len() {
		lit := c.Get(i)
		neg := lit.Negation()
		s.wl.wlistPb[neg] = append(s.wl.wlistPb[neg], c)
		c.pbData.watched[i] = true
		sum += c.Weight(i)
		i++
	}
}

func (s *Solver) watchCardAMO(c *Clause, card int) {
	s.wl.hasCardAMO = true
	// This is an AtMostOne constraint. At most one of the literals is false.
	// Any falsified literal propagates all other lits.
	// log.Printf("watching AMO %s", c.PBString())
	for i := 0; i < card+1; i++ {
		lit := c.Get(i)
		neg := lit.Negation()
		s.wl.wlistCardAMO[neg] = append(s.wl.wlistCardAMO[neg], c)
	}
}

// unwatch the given learned clause.
// NOTE: since it is only called when lbd > 2, we know for sure
// that ref is not a binary clause.
// We also know for sure this is a propositional clause in arena.
func (s *Solver) unwatchClauseRef(ref clauseRef) {
	arena := s.wl.arena
	for i := clauseRef(0); i < 2; i++ {
		neg := Lit(arena[ref+3+i]).Negation()
		w := s.wl.wlist[neg]
		j := 0
		for w[j].ref != ref {
			j++
		}
		last := len(w) - 1
		w[j] = w[last]
		s.wl.wlist[neg] = w[:last]
	}
}

// unwatch the given learned PB constraint.
// Note: this should only be called when c.PseudoBoolean() is true.
func (s *Solver) unwatchPB(c *Clause) {
	for i := range c.Len() {
		if !c.pbData.watched[i] {
			continue
		}
		neg := c.Get(i).Negation()
		j := 0
		length := len(s.wl.wlistPb[neg])
		// We're looking for the index of the clause.
		// This will panic if c is not in wlist[neg], but this shouldn't happen.
		for s.wl.wlistPb[neg][j] != c {
			j++
		}
		s.wl.wlistPb[neg][j] = s.wl.wlistPb[neg][length-1]
		s.wl.wlistPb[neg] = s.wl.wlistPb[neg][:length-1]
	}
}

type tier2Sorter watcherList

func (wl *tier2Sorter) Len() int { return len(wl.learnedTier2) }
func (wl *tier2Sorter) Swap(i, j int) {
	wl.learnedTier2[i], wl.learnedTier2[j] = wl.learnedTier2[j], wl.learnedTier2[i]
}
func (wl *tier2Sorter) Less(i, j int) bool {
	ri := wl.learnedTier2[i]
	rj := wl.learnedTier2[j]
	return math.Float32frombits(wl.arena[ri+1]) < math.Float32frombits(wl.arena[rj+1])
}

// reduceLearned removes low-utility learned clauses from Local and (when oversized) Tier 2.
func (s *Solver) reduceLearned() {
	arena := s.wl.arena
	if nbLocal := len(s.wl.learned); nbLocal > 0 {
		sort.Sort(&s.wl)
		limit := nbLocal / 2
		j := 0
		for i := range nbLocal {
			ref := s.wl.learned[i]
			hdr := arena[ref]
			if i < limit && hdr&bothMasks != bothMasks {
				s.Stats.NbDeleted++
				s.unwatchClauseRef(ref)
				arena[ref] = hdr | deletedMask
				s.wl.deadWords += 3 + int(arena[ref+2])
			} else {
				s.wl.learned[j] = ref
				j++
			}
		}
		s.wl.learned = s.wl.learned[:j]
	}

	if nbTier2 := len(s.wl.learnedTier2); nbTier2 > s.wl.nbMax {
		t2 := (*tier2Sorter)(&s.wl)
		sort.Sort(t2)
		limit := nbTier2 / 4
		j := 0
		for i := range nbTier2 {
			ref := s.wl.learnedTier2[i]
			hdr := arena[ref]
			if i < limit && hdr&bothMasks != bothMasks {
				s.Stats.NbDeleted++
				s.unwatchClauseRef(ref)
				arena[ref] = hdr | deletedMask
				s.wl.deadWords += 3 + int(arena[ref+2])
			} else {
				s.wl.learnedTier2[j] = ref
				j++
			}
		}
		s.wl.learnedTier2 = s.wl.learnedTier2[:j]
	} else if len(s.wl.learnedTier2) > 0 && len(s.wl.learned) == 0 {
		s.postponeNbMax()
	}

	if s.wl.deadWords*2 > len(s.wl.arena) {
		s.compactArena()
	}
}

func (s *Solver) compactArena() {
	arena := s.wl.arena
	newArena := s.wl.arenaScratch[:0]
	if cap(newArena) < len(arena)-s.wl.deadWords {
		newArena = make([]uint32, firstClauseRef, len(arena)-s.wl.deadWords)
	} else {
		newArena = newArena[:firstClauseRef]
	}
	copy(newArena[:firstClauseRef], arena[:firstClauseRef])

	read := uint32(firstClauseRef)
	end := uint32(len(arena))
	for read < end {
		hdr := arena[read]
		sz := arena[read+2]
		words := 3 + sz
		if hdr&deletedMask != 0 {
			read += words
			continue
		}
		newRef := uint32(len(newArena))
		newArena = append(newArena, arena[read:read+words]...)
		arena[read+1] = newRef // Forwarding address in old arena's activity word
		read += words
	}

	// Remap learned refs across all tiers
	for i, oldRef := range s.wl.learned {
		s.wl.learned[i] = clauseRef(arena[oldRef+1])
	}
	for i, oldRef := range s.wl.learnedTier2 {
		s.wl.learnedTier2[i] = clauseRef(arena[oldRef+1])
	}
	for i, oldRef := range s.wl.learnedCore {
		s.wl.learnedCore[i] = clauseRef(arena[oldRef+1])
	}
	// Remap watchers
	for _, wl := range s.wl.wlist {
		for k := range wl {
			wl[k].ref = clauseRef(arena[wl[k].ref+1])
		}
	}
	// Remap reasonRef for assigned variables on trail
	for _, lit := range s.trail {
		v := lit.Var()
		r := s.reasonRef[v]
		if r >= firstClauseRef && r&(binRefMask|pbRefMask) == 0 {
			s.reasonRef[v] = clauseRef(arena[r+1])
		}
	}

	s.wl.arena, s.wl.arenaScratch = newArena, arena[:0]
	s.wl.deadWords = 0
}

type watcherListPB watcherList // A type synonymous to sort PB constraints a little more efficiently.

func (wl *watcherListPB) Len() int      { return len(wl.learnedPB) }
func (wl *watcherListPB) Swap(i, j int) { wl.learnedPB[i], wl.learnedPB[j] = wl.learnedPB[j], wl.learnedPB[i] }

func (wl *watcherListPB) Less(i, j int) bool {
	return wl.learnedPB[i].activity < wl.learnedPB[j].activity
}

func (s *Solver) reduceLearnedPB() {
	wlpb := watcherListPB(s.wl)
	sort.Sort(&wlpb)
	nbLearned := len(s.wl.learnedPB)
	length := nbLearned / 2
	nbRemoved := 0
	for i := range length {
		c := s.wl.learnedPB[i]
		if c.isLocked() {
			continue
		}
		nbRemoved++
		s.Stats.NbDeleted++
		s.wl.learnedPB[i] = s.wl.learnedPB[nbLearned-nbRemoved]
		s.unwatchPB(c)
	}
	nbLearned -= nbRemoved
	s.wl.learnedPB = s.wl.learnedPB[:nbLearned]
}

// Adds the given learned clause ref and updates watchers.
func (s *Solver) addLearnedRef(ref clauseRef) {
	arena := s.wl.arena
	lbd := arena[ref] & lbdMask
	if lbd <= 2 {
		s.wl.learnedCore = append(s.wl.learnedCore, ref)
	} else if lbd <= 6 {
		s.wl.learnedTier2 = append(s.wl.learnedTier2, ref)
	} else {
		s.wl.learned = append(s.wl.learned, ref)
	}
	first := Lit(arena[ref+3])
	second := Lit(arena[ref+4])
	s.wl.wlist[first.Negation()] = append(s.wl.wlist[first.Negation()], watcher{other: second, ref: ref})
	s.wl.wlist[second.Negation()] = append(s.wl.wlist[second.Negation()], watcher{other: first, ref: ref})
	s.clauseBumpActivity(ref)
	if s.Certified {
		str := s.refString(ref)
		if s.CertChan == nil {
			fmt.Printf("%s\n", str)
		} else {
			s.CertChan <- str
		}
	}
}

// Adds the given learned PB clause and updates watchers.
func (s *Solver) addLearnedPB(c *Clause) {
	s.wl.learnedPB = append(s.wl.learnedPB, c)
	ref := s.watchClause(c)
	s.clauseBumpActivity(ref)
	if s.Certified {
		if s.CertChan == nil {
			fmt.Printf("%s\n", c.CNF())
		} else {
			s.CertChan <- c.CNF()
		}
	}
}

// Adds the given unit literal to the model at the top level.
func (s *Solver) addLearnedUnit(unit Lit) {
	s.setLit(unit, 1)
	if s.Certified {
		if s.CertChan == nil {
			fmt.Printf("%d 0\n", unit.Int())
		} else {
			s.CertChan <- fmt.Sprintf("%d 0", unit.Int())
		}
	}
}

// If l is negative, -lvl is returned. Else, lvl is returned.
func lvlToSignedLvl(l Lit, lvl decLevel) decLevel {
	if l.IsPositive() {
		return lvl
	}
	return -lvl
}

// Removes the first occurrence of c from lst.
// The element *must* be present into lst.
func removeFrom(lst []*Clause, c *Clause) []*Clause {
	i := 0
	for lst[i] != c {
		i++
	}
	last := len(lst) - 1
	lst[i] = lst[last]
	return lst[:last]
}

// Propagates literals in the trail starting from the ptrth, and returns a conflict clauseRef, or nullRef if none arose.
func (s *Solver) propagate(ptr int, lvl decLevel) clauseRef {
	litVal := s.litVal
	wlistBin := s.wl.wlistBin
	hasPb := s.wl.hasPb
	hasCardAMO := s.wl.hasCardAMO
	for ptr < len(s.trail) {
		lit := s.trail[ptr]
		// log.Printf("propagating %d", lit.Int())
		for _, other := range wlistBin[lit] {
			if st := litVal[other]; st == Indet { // Other was unbounded: propagate
				v2 := other.Var()
				s.reasonRef[v2] = binRefMask | clauseRef(lit.Negation())
				s.setLit(other, lvl)
				s.trail = append(s.trail, other)
			} else if st == Unsat { // Conflict here
				arena := s.wl.arena
				arena[binConflictRef+3] = uint32(other)
				arena[binConflictRef+4] = uint32(lit.Negation())
				return binConflictRef
			}
		}
		if confl := s.simplifyPropClauses(lit, lvl); confl != nullRef {
			return confl
		}
		if hasPb {
			for _, c := range s.wl.wlistPb[lit] {
				if c.PseudoBoolean() {
					if !s.simplifyPseudoBool(c, lvl) {
						return c.ref
					}
				} else {
					if !s.simplifyCardConstr(c, lvl) {
						return c.ref
					}
				}
			}
		}
		if hasCardAMO {
			for _, c := range s.wl.wlistCardAMO[lit] {
				if !s.simplifyCardAMOConstr(c, lvl) {
					return c.ref
				}
			}
		}
		ptr++
	}
	// No unsat clause was met
	return nullRef
}

// Unifies the given literal and returns a conflict clauseRef, or nullRef if no conflict arose.
func (s *Solver) unifyLiteral(lit Lit, lvl decLevel) clauseRef {
	s.setLit(lit, lvl)
	s.trail = append(s.trail, lit)
	return s.propagate(len(s.trail)-1, lvl)
}

func (s *Solver) unifyLiterals(lits []Lit, lvl decLevel) clauseRef {
	for _, lit := range lits {
		s.setLit(lit, lvl)
		s.trail = append(s.trail, lit)
	}
	for i := range lits {
		if confl := s.propagate(len(s.trail)-len(lits)-i, lvl); confl != nullRef {
			return confl
		}
	}
	return nullRef
}

func (s *Solver) propagateUnitRef(ref clauseRef, lvl decLevel, unit Lit) {
	v := unit.Var()
	s.reasonRef[v] = ref
	s.lockRef(ref)
	s.setLit(unit, lvl)
	s.trail = append(s.trail, unit)
}

func (s *Solver) propagateUnit(c *Clause, lvl decLevel, unit Lit) {
	v := unit.Var()
	s.reasonRef[v] = c.ref
	c.lock()
	s.setLit(unit, lvl)
	s.trail = append(s.trail, unit)
}

func (s *Solver) simplifyPropClauses(lit Lit, lvl decLevel) clauseRef {
	litVal := s.litVal
	negLit := lit.Negation()
	wlist := s.wl.wlist
	arena := s.wl.arena
	wl := wlist[lit]
	j := 0
	for i, w := range wl {
		if litVal[w.other] == Sat { // blocking literal is SAT? Don't explore clause!
			wl[j] = w
			j++
			continue
		}
		ref := w.ref
		lits := arena[ref+3 : ref+3+arena[ref+2]]
		// make sure lits[1] is negLit
		if lits[0] == uint32(negLit) {
			lits[0], lits[1] = lits[1], lits[0]
		}
		first := Lit(lits[0])
		w2 := watcher{other: first, ref: ref}
		firstStatus := litVal[first]
		if firstStatus == Sat { // Clause is already sat
			wl[j] = w2
			j++
		} else {
			found := false
			for k := 2; k < len(lits); k++ {
				if litK := Lit(lits[k]); litVal[litK] != Unsat {
					lits[1], lits[k] = uint32(litK), lits[1]
					neg := litK.Negation()
					wlist[neg] = append(wlist[neg], w2)
					found = true
					break
				}
			}
			if !found { // No free lit found: unit propagation or UNSAT
				wl[j] = w2
				j++
				if firstStatus == Unsat {
					copy(wl[j:], wl[i+1:]) // Keep remaining clauses
					wlist[lit] = wl[:len(wl)-((i+1)-j)]
					return ref
				}
				s.propagateUnitRef(ref, lvl, first)
			}
		}
	}
	wlist[lit] = wl[:j]
	return nullRef
}

// simplifyCardConstr simplifies a constraint of cardinality > 1, but with all weights = 1.
// returns false iff the clause cannot be satisfied.
func (s *Solver) simplifyCardConstr(clause *Clause, lvl decLevel) bool {
	length := clause.Len()
	card := clause.Cardinality()
	nbTrue := 0
	nbFalse := 0
	nbUnb := 0
	for i := range length {
		lit := clause.Get(i)
		switch s.litStatus(lit) {
		case Indet:
			nbUnb++
		case Sat:
			nbTrue++
			if nbTrue == card {
				return true
			}
		case Unsat:
			nbFalse++
			if length-nbFalse < card {
				return false
			}
		}
		if nbUnb+nbTrue > card {
			break
		}
	}
	if nbUnb+nbTrue == card {
		// All unbounded lits must be bound to make the clause true
		i := 0
		for nbUnb > 0 {
			lit := clause.Get(i)
			if s.model[lit.Var()] == 0 {
				s.propagateUnit(clause, lvl, lit)
				nbUnb--
			} else {
				i++
			}
		}
		return true
	}
	s.swapFalse(clause)
	return true
}

// simplifyCardAMOConstr simplifies the special cardinality constraints where card == length -1, and returns false iff the constraint is UNSAT.
// Whenever a literal is false, all other literals must be true.
// This is a special case, which can be dealt with slightly more efficiently than more general cases.
func (s *Solver) simplifyCardAMOConstr(clause *Clause, lvl decLevel) bool {
	card := clause.Cardinality()
	length := card + 1
	foundFalse := false
	for i := range length {
		lit := clause.Get(i)
		if s.litStatus(lit) == Unsat {
			if foundFalse { // A second false lit
				return false
			}
			foundFalse = true
		}
	}
	// All unbounded lits must be bound to make the clause true
	for i := range length {
		lit := clause.Get(i)
		if s.model[lit.Var()] == 0 {
			s.propagateUnit(clause, lvl, lit)
		}
	}
	return true
}

// swapFalse swaps enough literals from the clause so that all watching literals are either true or unbounded lits.
// Must only be called when there a at least cardinality + 1 true and unbounded lits.
func (s *Solver) swapFalse(clause *Clause) {
	card := clause.Cardinality()
	i := 0
	j := card + 1
	for i < card+1 {
		lit := clause.Get(i)
		for s.litStatus(lit) != Unsat {
			i++
			if i == card+1 {
				return
			}
			lit = clause.Get(i)
		}
		lit = clause.Get(j)
		for s.litStatus(lit) == Unsat {
			j++
			lit = clause.Get(j)
		}
		ni := &s.wl.wlistPb[clause.Get(i).Negation()]
		nj := &s.wl.wlistPb[clause.Get(j).Negation()]
		clause.swap(i, j)
		*ni = removeFrom(*ni, clause)
		*nj = append(*nj, clause)
		i++
		j++
	}
}

// slackSum returns slack value for c and whether the clause is already sat or not.
// The slack value is defined as sum of weights - cardinality - sum of weights of falsified lits.
// It can be negative, meaning the whole constraint is falsified.
// If it's 0 or above, it means all literals with a weight >= slack must be propagated.
// If the clause is already satisfied, the slack value shall not be used.
// This is mostly useful for PB constraints.
func (s *Solver) slackSum(c *Clause) (slack int, sat bool) {
	card := c.Cardinality()
	slack = -card
	sum := 0
	for i, w := range c.pbData.weights {
		status := s.litStatus(c.Get(i))
		switch status {
		case Indet:
			slack += w
		case Sat:
			slack += w
			sum += w
			if sum >= card {
				return slack, true
			}
		}
	}
	return slack, false
}

// propagateAll propagates all unbounded literals from c as unit literals
func (s *Solver) propagateAll(c *Clause, lvl decLevel) {
	for i := range c.Len() {
		if lit := c.Get(i); s.litStatus(lit) == Indet {
			s.propagateUnit(c, lvl, lit)
		}
	}
}

func (s *Solver) simplifyPseudoBool(clause *Clause, lvl decLevel) bool {
	foundUnit := true
	for foundUnit {
		slack, sat := s.slackSum(clause)
		if sat {
			return true
		}
		if slack < 0 {
			return false
		}
		if slack == 0 {
			s.propagateAll(clause, lvl)
			return true
		}
		foundUnit = false
		for i := range clause.Len() {
			lit := clause.Get(i)
			if s.litStatus(lit) == Indet && clause.Weight(i) > slack { // lit will be propagated
				s.propagateUnit(clause, lvl, lit)
				foundUnit = true
			}
		}
	}
	s.updateWatchPB(clause)
	return true
}

func (s *Solver) updateWatchPB(clause *Clause) {
	weightWatched := 0
	i := 0
	card := clause.Cardinality()
	for weightWatched <= card && i < clause.Len() {
		lit := clause.Get(i)
		if s.litStatus(lit) == Unsat {
			if clause.pbData.watched[i] {
				ni := &s.wl.wlistPb[lit.Negation()]
				*ni = removeFrom(*ni, clause)
				clause.pbData.watched[i] = false
			}
		} else {
			weightWatched += clause.Weight(i)
			if !clause.pbData.watched[i] {
				ni := &s.wl.wlistPb[lit.Negation()]
				*ni = append(*ni, clause)
				clause.pbData.watched[i] = true
			}
		}
		i++
	}
	// If there are some more watched literals, they are now useless
	for i := i; i < clause.Len(); i++ {
		if clause.pbData.watched[i] {
			ni := &s.wl.wlistPb[clause.Get(i).Negation()]
			*ni = removeFrom(*ni, clause)
			clause.pbData.watched[i] = false
		}
	}
}
