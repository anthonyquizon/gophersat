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

// addClauseLits is a helper function for learnClause.
// It deals with lits from the conflict clause.
func (s *Solver) addClauseLits(confl *Clause, lvl decLevel, seen []uint32, stamp, stampLvl uint32, lits []Lit) ([]Lit, int) {
	nbLvl := 0
	for _, l := range confl.lits {
		if s.litStatus(l) != Unsat {
			// In clauses where cardinality > 1, some lits might be true in the conflict clause: ignore them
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

// learnClause creates a conflict clause and returns either:
// - the clause itself, if its len is at least 2,
// - a nil clause and a unit literal, if its len is exactly 1,
// - a nil clause and -1, if the empty clause was learned.
func (s *Solver) learnClause(confl *Clause, lvl decLevel) (learned *Clause, unit Lit) {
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
			return nil, -1
		}
		ptr--
		nbLvl--
		if reason := s.reason[v]; reason != nil {
			s.clauseBumpActivity(reason)
			for _, lit := range reason.lits {
				if v2 := lit.Var(); seen[v2] < stamp {
					if s.litStatus(lit) != Unsat { // In clauses where cardinality > 1, some lits might be true in the conflict clause: ignore them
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
		// fmt.Printf("learned unit %d, trail is %s\n", lits[0].Int(), s.trailString())
		return nil, lits[0]
	}
	lits2 := make([]Lit, sz)
	copy(lits2, lits[:sz])
	learned = NewLearnedClause(lits2)
	learned.computeLbd(s.model)
	// fmt.Printf("learned clause %s, trail is %s\n", learned.CNF(), s.trailString())
	return learned, -1
}

// minimizeLearned reduces (if possible) the length of the learned clause and returns the size
// of the new list of lits.
func (s *Solver) minimizeLearned(seen []uint32, stamp uint32, learned []Lit) int {
	sz := 1
	for i := 1; i < len(learned); i++ {
		if reason := s.reason[learned[i].Var()]; reason == nil {
			learned[sz] = learned[i]
			sz++
		} else {
			for _, lit := range reason.lits {
				if seen[lit.Var()] < stamp {
					learned[sz] = learned[i]
					sz++
					break
				}
			}
		}
	}
	return sz
}
