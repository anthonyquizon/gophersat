package solver

import "math"

// computeLbd computes and sets c's LBD (Literal Block Distance).
func (c *Clause) computeLbd(model Model) {
	c.setLbd(1)
	curLvl := abs(model[c.Get(0).Var()])
	for i := range c.Len() {
		lit := c.Get(i)
		if lvl := abs(model[lit.Var()]); lvl != curLvl {
			curLvl = lvl
			c.incLbd()
		}
	}
}

// computeLbdRef computes and sets LBD on an arena clause.
func (s *Solver) computeLbdRef(ref clauseRef) {
	arena := s.wl.arena
	sz := arena[ref+2]
	lbd := uint32(1)
	curLvl := abs(s.model[Lit(arena[ref+3]).Var()])
	for i := uint32(1); i < sz; i++ {
		lit := Lit(arena[ref+3+i])
		if lvl := abs(s.model[lit.Var()]); lvl != curLvl {
			curLvl = lvl
			lbd++
		}
	}
	arena[ref] = (arena[ref] & ^lbdMask) | (lbd & lbdMask)
}

// addClauseLits is a helper function for learnClause.
// It deals with lits from the conflict clause.
func (s *Solver) addClauseLits(confl clauseRef, lvl decLevel, seen []uint32, stamp, stampLvl uint32, lits []Lit) ([]Lit, int) {
	nbLvl := 0
	if confl&pbRefMask != 0 {
		for _, l := range s.wl.pbClauses[confl&refMask].lits {
			if s.litStatus(l) != Unsat {
				continue
			}
			v := l.Var()
			s.varBumpActivity(v)
			if abs(s.model[v]) == lvl {
				seen[v] = stampLvl
				nbLvl++
			} else {
				seen[v] = stamp
				lits = append(lits, l)
			}
		}
		return lits, nbLvl
	}
	arena := s.wl.arena
	sz := arena[confl+2]
	for i := uint32(0); i < sz; i++ {
		l := Lit(arena[confl+3+i])
		if s.litStatus(l) != Unsat {
			continue
		}
		v := l.Var()
		s.varBumpActivity(v)
		if abs(s.model[v]) == lvl {
			seen[v] = stampLvl
			nbLvl++
		} else {
			seen[v] = stamp
			lits = append(lits, l)
		}
	}
	return lits, nbLvl
}

// learnClause creates a conflict clause and returns:
// - (ref, -1, -1) if a learned clause of len >= 3 was allocated in arena
// - (nullRef, lits[0], lits[1]) if a binary clause was learned
// - (nullRef, lits[0], -1) if a unit clause was learned
// - (nullRef, -1, -1) if the empty clause was learned (top-level conflict).
func (s *Solver) learnClause(confl clauseRef, lvl decLevel) (learned clauseRef, unit Lit, binOther Lit) {
	s.clauseBumpActivity(confl)
	if s.learnStamp >= math.MaxUint32-2 {
		clear(s.learnSeen)
		s.learnStamp = 0
	}
	s.learnStamp += 2
	stamp := s.learnStamp
	stampLvl := stamp + 1
	seen := s.learnSeen

	lits := s.learnLits[:1] // Not 0: make room for asserting literal
	// nbLvl is the nb of vars in lvl currently used
	lits, nbLvl := s.addClauseLits(confl, lvl, seen, stamp, stampLvl, lits)
	ptr := len(s.trail) - 1 // Pointer in propagation trail
	for nbLvl > 1 {         // We will stop once we only have one lit from current level.
		for seen[s.trail[ptr].Var()] != stampLvl {
			vTrail := s.trail[ptr].Var()
			if abs(s.model[vTrail]) == lvl { // This var was deduced afterwards and was not a reason for the conflict
				seen[vTrail] = stamp
			}
			ptr--
		}
		v := s.trail[ptr].Var()
		if s.assumptions[v] {
			// Now we only have assumed lits: this is a top-level conflict
			s.learnLits = lits[:0]
			return nullRef, -1, -1
		}
		ptr--
		nbLvl--
		if reason := s.reasonRef[v]; reason != nullRef {
			if reason&binRefMask != 0 {
				lit := Lit(reason & ^binRefMask)
				if v2 := lit.Var(); seen[v2] < stamp && s.litStatus(lit) == Unsat {
					s.varBumpActivity(v2)
					if abs(s.model[v2]) == lvl {
						seen[v2] = stampLvl
						nbLvl++
					} else {
						seen[v2] = stamp
						lits = append(lits, lit)
					}
				}
			} else if reason&pbRefMask != 0 {
				s.clauseBumpActivity(reason)
				for _, lit := range s.wl.pbClauses[reason&refMask].lits {
					if v2 := lit.Var(); seen[v2] < stamp {
						if s.litStatus(lit) != Unsat {
							continue
						}
						s.varBumpActivity(v2)
						if abs(s.model[v2]) == lvl {
							seen[v2] = stampLvl
							nbLvl++
						} else {
							seen[v2] = stamp
							lits = append(lits, lit)
						}
					}
				}
			} else {
				s.clauseBumpActivity(reason)
				arena := s.wl.arena
				sz := arena[reason+2]
				for i := uint32(0); i < sz; i++ {
					lit := Lit(arena[reason+3+i])
					if v2 := lit.Var(); seen[v2] < stamp {
						if s.litStatus(lit) != Unsat {
							continue
						}
						s.varBumpActivity(v2)
						if abs(s.model[v2]) == lvl {
							seen[v2] = stampLvl
							nbLvl++
						} else {
							seen[v2] = stamp
							lits = append(lits, lit)
						}
					}
				}
			}
		}
	}
	for j := ptr; j >= 0; j-- { // Look for last lit from lvl and use it as asserting lit
		if l := s.trail[j]; seen[l.Var()] == stampLvl {
			lits[0] = l.Negation()
			break
		}
	}
	s.varDecayActivity()
	s.clauseDecayActivity()
	s.sortLiterals(lits)
	sz := s.minimizeLearned(seen, stamp, lits)
	s.learnLits = lits[:0]
	if sz == 1 {
		return nullRef, lits[0], -1
	}
	if sz == 2 {
		return nullRef, lits[0], lits[1]
	}
	ref := s.wl.allocClause(lits[:sz], true)
	s.computeLbdRef(ref)
	return ref, -1, -1
}

// minimizeLearned reduces (if possible) the length of the learned clause using
// recursive implication-graph minimization and returns the size of the new list of lits.
func (s *Solver) minimizeLearned(seen []uint32, stamp uint32, learned []Lit) int {
	if len(learned) <= 2 {
		return len(learned)
	}
	if s.minStamp >= math.MaxUint32-2 {
		clear(s.minCache)
		s.minStamp = 0
	}
	s.minStamp += 2
	minRed := s.minStamp
	minKeep := minRed + 1

	var abstractLevels uint64
	for _, l := range learned[1:] {
		abstractLevels |= 1 << (uint(abs(s.model[l.Var()])) & 63)
	}

	sz := 1
	for i := 1; i < len(learned); i++ {
		v := learned[i].Var()
		if s.reasonRef[v] == nullRef || !s.litRedundant(v, abstractLevels, seen, stamp, minRed, minKeep) {
			learned[sz] = learned[i]
			sz++
		}
	}
	return sz
}

func (s *Solver) litRedundant(startV Var, abstractLevels uint64, seen []uint32, stamp, minRed, minKeep uint32) bool {
	stack := append(s.minStack[:0], startV)
	toClear := s.minClear[:0]
	minCache := s.minCache
	arena := s.wl.arena
	steps := 0

	checkLit := func(lit Lit) (ok bool) {
		v2 := lit.Var()
		if seen[v2] >= stamp || minCache[v2] == minRed {
			return true
		}
		lvl2 := abs(s.model[v2])
		if lvl2 <= 1 && s.reasonRef[v2] == nullRef && !s.assumptions[v2] {
			return true
		}
		if s.reasonRef[v2] == nullRef || minCache[v2] == minKeep || (abstractLevels&(1<<(uint(lvl2)&63))) == 0 || steps >= 500 {
			return false
		}
		minCache[v2] = minRed
		toClear = append(toClear, v2)
		stack = append(stack, v2)
		steps++
		return true
	}

	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		reason := s.reasonRef[v]
		if reason&binRefMask != 0 {
			if !checkLit(Lit(reason & ^binRefMask)) {
				for _, cv := range toClear {
					minCache[cv] = 0
				}
				minCache[startV] = minKeep
				s.minStack = stack[:0]
				s.minClear = toClear[:0]
				return false
			}
		} else if reason&pbRefMask != 0 {
			for _, lit := range s.wl.pbClauses[reason&refMask].lits {
				if lit.Var() == v {
					continue
				}
				if !checkLit(lit) {
					for _, cv := range toClear {
						minCache[cv] = 0
					}
					minCache[startV] = minKeep
					s.minStack = stack[:0]
					s.minClear = toClear[:0]
					return false
				}
			}
		} else {
			cSz := arena[reason+2]
			for k := uint32(0); k < cSz; k++ {
				lit := Lit(arena[reason+3+k])
				if lit.Var() == v {
					continue
				}
				if !checkLit(lit) {
					for _, cv := range toClear {
						minCache[cv] = 0
					}
					minCache[startV] = minKeep
					s.minStack = stack[:0]
					s.minClear = toClear[:0]
					return false
				}
			}
		}
	}
	s.minStack = stack[:0]
	s.minClear = toClear[:0]
	return true
}
