package solver

import "fmt"

// vivify attempts to shorten core and tier-2 learned clauses by temporarily
// propagating the negations of their literals at decision level 2.
// Must be called at decision level 1 (all higher bindings cleaned up).
// Returns false iff UNSAT is detected at level 1.
func (s *Solver) vivify() bool {
	if s.Optim() || s.CuttingPlanes {
		return true
	}
	const maxClauses = 150
	processed := 0

	vivifySlice := func(refs []clauseRef) ([]clauseRef, bool) {
		j := 0
		for i := range refs {
			ref := refs[i]
			arena := s.wl.arena
			hdr := arena[ref]
			if hdr&deletedMask != 0 {
				continue
			}
			if processed >= maxClauses || hdr&bothMasks == bothMasks {
				refs[j] = ref
				j++
				continue
			}
			sz := arena[ref+2]
			if sz < 3 {
				refs[j] = ref
				j++
				continue
			}
			processed++

			lits := s.vivifyBuf[:0]
			satAtRoot := false
			for k := uint32(0); k < sz; k++ {
				l := Lit(arena[ref+3+k])
				st := s.litVal[l]
				if st == Sat {
					satAtRoot = true
					break
				}
				if st != Unsat {
					lits = append(lits, l)
				}
			}
			s.vivifyBuf = lits[:0]
			if satAtRoot {
				s.unwatchClauseRef(ref)
				arena[ref] = hdr | deletedMask
				s.wl.deadWords += 3 + int(sz)
				continue
			}
			if len(lits) == 0 {
				s.setUnsat()
				return refs[:j], false
			}

			newLits := s.vivifyNew[:0]
			if len(lits) > 1 {
				for _, lit := range lits {
					st := s.litVal[lit]
					if st == Sat {
						newLits = append(newLits, lit)
						break
					}
					if st == Unsat {
						continue
					}
					newLits = append(newLits, lit)
					if confl := s.unifyLiteral(lit.Negation(), 2); confl != nullRef {
						break
					}
				}
				s.cleanupBindings(1)
			} else {
				newLits = append(newLits, lits[0])
			}
			s.vivifyNew = newLits[:0]

			if len(newLits) >= int(sz) {
				refs[j] = ref
				j++
				continue
			}

			// Clause was shortened!
			s.unwatchClauseRef(ref)
			arena[ref] = hdr | deletedMask
			s.wl.deadWords += 3 + int(sz)

			switch len(newLits) {
			case 0:
				s.setUnsat()
				return refs[:j], false
			case 1:
				unit := newLits[0]
				if s.litVal[unit] == Unsat {
					s.setUnsat()
					return refs[:j], false
				}
				if s.litVal[unit] == Indet {
					s.Stats.NbUnitLearned++
					s.addLearnedUnit(unit)
					if s.unifyLiteral(unit, 1) != nullRef {
						s.setUnsat()
						return refs[:j], false
					}
				}
			case 2:
				s.Stats.NbBinaryLearned++
				s.wl.nbBinLearned++
				s.watchBinary(newLits[0], newLits[1])
				if s.Certified {
					cert := fmt.Sprintf("%d %d 0", newLits[0].Int(), newLits[1].Int())
					if s.CertChan == nil {
						fmt.Printf("%s\n", cert)
					} else {
						s.CertChan <- cert
					}
				}
			default:
				newRef := s.wl.allocClause(newLits, true)
				oldLbd := hdr & lbdMask
				if uint32(len(newLits)) < oldLbd {
					oldLbd = uint32(len(newLits))
				}
				s.wl.arena[newRef] = (s.wl.arena[newRef] & ^lbdMask) | oldLbd
				first := newLits[0]
				second := newLits[1]
				s.wl.wlist[first.Negation()] = append(s.wl.wlist[first.Negation()], watcher{other: second, ref: newRef})
				s.wl.wlist[second.Negation()] = append(s.wl.wlist[second.Negation()], watcher{other: first, ref: newRef})
				if s.Certified {
					str := s.refString(newRef)
					if s.CertChan == nil {
						fmt.Printf("%s\n", str)
					} else {
						s.CertChan <- str
					}
				}
				refs[j] = newRef
				j++
			}
		}
		return refs[:j], true
	}

	var ok bool
	if s.wl.learnedCore, ok = vivifySlice(s.wl.learnedCore); !ok {
		return false
	}
	if processed < maxClauses {
		if s.wl.learnedTier2, ok = vivifySlice(s.wl.learnedTier2); !ok {
			return false
		}
	}
	if s.wl.deadWords*2 > len(s.wl.arena) {
		s.compactArena()
	}
	return true
}

// probeLiterals performs failed literal probing at decision level 1 for variables
// involved in binary clauses. Returns false iff UNSAT is detected at level 1.
func (s *Solver) probeLiterals() bool {
	if s.Optim() || s.CuttingPlanes {
		return true
	}
	const maxProbes = 100
	probed := 0
	for v := 0; v < s.nbVars && probed < maxProbes; v++ {
		if s.model[v] != 0 {
			continue
		}
		pos := Var(v).Lit()
		neg := pos.Negation()
		if len(s.wl.wlistBin[pos]) == 0 && len(s.wl.wlistBin[neg]) == 0 {
			continue
		}
		probed++
		if confl := s.unifyLiteral(pos, 2); confl != nullRef {
			s.cleanupBindings(1)
			s.Stats.NbUnitLearned++
			s.addLearnedUnit(neg)
			if s.unifyLiteral(neg, 1) != nullRef {
				s.setUnsat()
				return false
			}
			continue
		}
		s.cleanupBindings(1)

		if confl := s.unifyLiteral(neg, 2); confl != nullRef {
			s.cleanupBindings(1)
			s.Stats.NbUnitLearned++
			s.addLearnedUnit(pos)
			if s.unifyLiteral(pos, 1) != nullRef {
				s.setUnsat()
				return false
			}
			continue
		}
		s.cleanupBindings(1)
	}
	return true
}
