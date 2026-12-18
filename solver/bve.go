package solver

type bveWitness struct {
	v          Var
	posClauses [][]Lit
	negClauses [][]Lit
}

type bveItem struct {
	ref      clauseRef // non-zero for arena clause, 0 for binary
	lits     []Lit     // literals of the clause
	deleted  bool
}

// preprocessBVE performs Bounded Variable Elimination (BVE) on pure CNF problems
// before search, pushing elimination witnesses so Model() reconstructs eliminated vars.
func (s *Solver) preprocessBVE() bool {
	if s.bveDone || s.incremental || s.Certified || s.Optim() || s.CuttingPlanes || len(s.wl.pbClauses) > 0 || s.nbVars > 50_000 {
		return true
	}
	s.bveDone = true
	if len(s.wl.origClauses) < 50 {
		return true
	}

	var items []*bveItem
	occ := make([][]*bveItem, s.nbVars*2)

	// Collect active binary clauses (a < b to avoid duplicates)
	for negA, list := range s.wl.wlistBin {
		a := Lit(negA).Negation()
		for _, b := range list {
			if a < b {
				it := &bveItem{lits: []Lit{a, b}}
				items = append(items, it)
				occ[a] = append(occ[a], it)
				occ[b] = append(occ[b], it)
			}
		}
	}

	// Collect active arena clauses
	arena := s.wl.arena
	read := uint32(firstClauseRef)
	end := uint32(len(arena))
	for read < end {
		hdr := arena[read]
		sz := arena[read+2]
		if hdr&deletedMask == 0 {
			lits := make([]Lit, sz)
			for i := uint32(0); i < sz; i++ {
				lits[i] = Lit(arena[read+3+i])
			}
			it := &bveItem{ref: read, lits: lits}
			items = append(items, it)
			for _, l := range lits {
				occ[l] = append(occ[l], it)
			}
		}
		read += 3 + sz
	}

	if s.eliminated == nil {
		s.eliminated = make([]bool, s.nbVars)
	}

	removeBin := func(a, b Lit) {
		na := a.Negation()
		wb := s.wl.wlistBin[na]
		for i, x := range wb {
			if x == b {
				wb[i] = wb[len(wb)-1]
				s.wl.wlistBin[na] = wb[:len(wb)-1]
				break
			}
		}
		nb := b.Negation()
		wb2 := s.wl.wlistBin[nb]
		for i, x := range wb2 {
			if x == a {
				wb2[i] = wb2[len(wb2)-1]
				s.wl.wlistBin[nb] = wb2[:len(wb2)-1]
				break
			}
		}
	}

	deleteItem := func(it *bveItem) {
		if it.deleted {
			return
		}
		it.deleted = true
		if it.ref == 0 {
			removeBin(it.lits[0], it.lits[1])
		} else {
			s.unwatchClauseRef(it.ref)
			s.wl.arena[it.ref] |= deletedMask
			s.wl.deadWords += 3 + len(it.lits)
		}
	}

	const maxOcc = 8
	const maxElim = 2000
	eliminatedCount := 0
	var resBuf []Lit

	for v := 0; v < s.nbVars && eliminatedCount < maxElim; v++ {
		if s.model[v] != 0 || s.assumptions[v] || s.eliminated[v] {
			continue
		}
		posLit := Var(v).Lit()
		negLit := posLit.Negation()

		// Filter live occurrences
		var posList, negList []*bveItem
		for _, it := range occ[posLit] {
			if !it.deleted {
				posList = append(posList, it)
			}
		}
		for _, it := range occ[negLit] {
			if !it.deleted {
				negList = append(negList, it)
			}
		}
		occ[posLit] = posList
		occ[negLit] = negList

		if len(posList) == 0 && len(negList) == 0 {
			continue
		}
		if len(posList) > maxOcc || len(negList) > maxOcc {
			continue
		}

		// Compute resolvents and check clause count bound
		var resolvents [][]Lit
		exceeded := false
		limit := len(posList) + len(negList)
		for _, cp := range posList {
			for _, cn := range negList {
				resBuf = resBuf[:0]
				taut := false
				for _, l := range cp.lits {
					if l != posLit {
						resBuf = append(resBuf, l)
					}
				}
				for _, l := range cn.lits {
					if l == negLit {
						continue
					}
					dup := false
					for _, r := range resBuf {
						if r == l {
							dup = true
							break
						}
						if r == l.Negation() {
							taut = true
							break
						}
					}
					if taut {
						break
					}
					if !dup {
						resBuf = append(resBuf, l)
					}
				}
				if taut {
					continue
				}
				if len(resolvents) >= limit {
					exceeded = true
					break
				}
				rc := make([]Lit, len(resBuf))
				copy(rc, resBuf)
				resolvents = append(resolvents, rc)
			}
			if exceeded {
				break
			}
		}
		if exceeded {
			continue
		}

		// Save positive and negative clauses as witness for model reconstruction / BVE restoration
		posCopy := make([][]Lit, len(posList))
		for i, cp := range posList {
			posCopy[i] = cp.lits
		}
		negCopy := make([][]Lit, len(negList))
		for i, cn := range negList {
			negCopy[i] = cn.lits
		}
		s.witnesses = append(s.witnesses, bveWitness{v: Var(v), posClauses: posCopy, negClauses: negCopy})
		s.eliminated[v] = true
		s.model[v] = 1 // Mark non-zero so decision queues skip v; reconstructed on SAT
		eliminatedCount++

		for _, cp := range posList {
			deleteItem(cp)
		}
		for _, cn := range negList {
			deleteItem(cn)
		}

		// Add resolvents (filtering level-1 assigned literals first)
		for _, res := range resolvents {
			sat := false
			j := 0
			for _, l := range res {
				st := s.litVal[l]
				if st == Sat {
					sat = true
					break
				}
				if st == Indet {
					res[j] = l
					j++
				}
			}
			if sat {
				continue
			}
			res = res[:j]
			switch len(res) {
			case 0:
				s.setUnsat()
				return false
			case 1:
				unit := res[0]
				if s.litVal[unit] == Unsat {
					s.setUnsat()
					return false
				}
				if s.litVal[unit] == Indet {
					s.Stats.NbUnitLearned++
					s.addLearnedUnit(unit)
					if s.unifyLiteral(unit, 1) != nullRef {
						s.setUnsat()
						return false
					}
				}
			case 2:
				s.watchBinary(res[0], res[1])
				it := &bveItem{lits: res}
				occ[res[0]] = append(occ[res[0]], it)
				occ[res[1]] = append(occ[res[1]], it)
			default:
				ref := s.wl.allocClause(res, false)
				s.wl.wlist[res[0].Negation()] = append(s.wl.wlist[res[0].Negation()], watcher{other: res[1], ref: ref})
				s.wl.wlist[res[1].Negation()] = append(s.wl.wlist[res[1].Negation()], watcher{other: res[0], ref: ref})
				it := &bveItem{ref: ref, lits: res}
				for _, l := range res {
					occ[l] = append(occ[l], it)
				}
			}
		}
	}

	if s.wl.deadWords*2 > len(s.wl.arena) {
		s.compactArena()
	}
	return true
}

// restoreBVE restores eliminated variables and their clauses if incremental calls
// (AppendClause / Assume) are made after Solve().
func (s *Solver) restoreBVE() {
	if len(s.witnesses) == 0 {
		return
	}
	s.cleanupBindings(1)
	for i := len(s.witnesses) - 1; i >= 0; i-- {
		w := s.witnesses[i]
		s.eliminated[w.v] = false
		s.model[w.v] = 0
		for _, cl := range w.posClauses {
			s.appendClause(NewClause(cl))
		}
		for _, cl := range w.negClauses {
			s.appendClause(NewClause(cl))
		}
	}
	s.witnesses = nil
	s.rebuildOrderHeap()
}
func (s *Solver) reconstructModel() {
	for i := len(s.witnesses) - 1; i >= 0; i-- {
		w := s.witnesses[i]
		needTrue := false
		for _, cl := range w.posClauses {
			sat := false
			for _, l := range cl {
				if l.Var() == w.v {
					continue
				}
				if (s.model[l.Var()] > 0) == l.IsPositive() {
					sat = true
					break
				}
			}
			if !sat {
				needTrue = true
				break
			}
		}
		if needTrue {
			s.model[w.v] = 1
		} else {
			s.model[w.v] = -1
		}
	}
}
