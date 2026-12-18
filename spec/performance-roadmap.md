# Gophersat Performance Roadmap Toward State-of-the-Art

This document outlines the architecture, bottlenecks, and staged engineering roadmap for bringing `gophersat`'s CDCL SAT solver closer to state-of-the-art C/C++ solvers (such as CaDiCaL and Kissat) while staying in pure Go (with optional per-architecture assembly/SIMD where beneficial).

## 1. Completed Baseline Optimizations

The following optimizations have already been implemented and verified against the solver test suite and benchmarks on Apple M3 (`darwin/arm64`):

- **Zero-allocation conflict analysis ([learn.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/learn.go), [sort.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/sort.go))**:
  - Replaced per-conflict `make([]bool, s.nbVars*2)` allocations with a stamp-based `learnSeen []uint32` array (`learnStamp`) and reusable `learnLits []Lit` and `clauseSorter` buffers on `Solver`.
  - Changed the asserting-literal scan in `learnClause` to walk backwards from `ptr` instead of scanning from index `0` of `s.trail`.
- **Compact `litVal []Status` lookup table ([solver.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/solver.go), [watcher.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/watcher.go))**:
  - Replaced 8-byte `model[l.Var()]` lookups and sign/zero branching in `litStatus` with a 1-byte-per-literal `litVal []Status` table (`2 * nbVars` bytes), improving L1D cache density and branch prediction.
- **VSIDS heap compaction ([queue.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/queue.go))**:
  - Switched `content` and `indices` from `[]int` to `[]int32` and hoisted loop-invariant slice/activity loads in `percolateUp` and `percolateDown`.
- **BCP fast paths ([watcher.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/watcher.go))**:
  - Added `hasPb` and `hasCardAMO` flags on `watcherList` so pure CNF problems skip PB/cardinality loops during propagation.
  - Hoisted `litVal`, `wlist`, and `c.lits` in `simplifyPropClauses` and `propagate`.
- **ARM64 NEON SIMD activity rescaling ([simd_arm64.s](file:///Users/anthonyquizon/Development/coding/gophersat/solver/simd_arm64.s), [simd_arm64.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/simd_arm64.go), [simd_other.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/simd_other.go))**:
  - Vectorized `scaleFloat64` using 4×-unrolled ARM64 NEON `FMUL .2D` (8 `float64` values per iteration), with a pure-Go fallback on non-`arm64` architectures.

## 2. Why SOTA Solvers Are Still Faster

Profiling `BenchmarkSolverGSS` after the optimizations above shows two dominant remaining costs:
1. **GC & memory scavenging (`runtime.madvise`)**: Every learned clause allocates a `*Clause` struct and a `[]Lit` backing array, creating pointer graphs that Go's GC must scan and sweep.
2. **Pointer chasing & search-tree size**: Checking a watched clause requires dereferencing `watcher.clause` -> `Clause.lits`, and `gophersat` currently lacks inprocessing (formula simplification during search).

## 3. Staged Roadmap

### Phase 1: Zero-GC Flat Clause Arena & Inline Binary Watches
- **Goal:** Eliminate `*Clause` heap pointers and GC scanning in the CDCL hot path.
- **Design:**
  - Store propositional clauses in a contiguous `arena []uint32` (header words for flags/LBD/size/activity + `Lit` words), referenced by a 32-bit `clauseRef` (`uint32`) instead of `*Clause`.
  - Keep `pbData` / PB constraints separate (since `CuttingPlanes` and PB constraints are infrequent in pure CNF).
  - Compact the arena during `reduceLearned` (live-clause compaction, similar to MiniSat/CaDiCaL) so deleted learned clauses don't fragment memory.
  - Store binary clauses directly in `wlistBin` without allocating any arena clause entry.

### Phase 2: Modern Conflict Analysis & Tiered Clause Database
- **Goal:** Shorter learned clauses and better retention of high-utility clauses.
- **Design:**
  - **Recursive clause minimization:** Extend `minimizeLearned` in [learn.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/learn.go) to recursively traverse the implication graph (bounded by depth/work budget and level bitmasks).
  - **Three-tier learned clause DB:** Split learned clauses into **Core** (LBD ≤ 2, permanent), **Tier 2** (moderate LBD, aged slowly), and **Local** (flushed aggressively) rather than sorting all learned clauses in a single slice.
  - **On-the-fly self-subsumption (OTFS)** and **chronological backtracking** (with careful proof/RUP verification).

### Phase 3: Decision Heuristics, Mode Switching & Restarts
- **Goal:** Escape local minima and reduce search-tree size on structured/industrial instances.
- **Design:**
  - **Focused vs. Stable mode switching:** Alternate between focused mode (aggressive restarts + **VMTF** Move-to-Front O(1) decision queue, avoiding heap `percolateUp`) and stable mode (longer runs + VSIDS + target-phase saving).
  - **Target phases & rephasing:** Periodically save the longest conflict-free trail's phases and rephase variables to diversify search.
  - **EMA-based Glucose restarts:** Replace fixed-window LBD averages in [lbd.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/lbd.go) with fast/slow exponential moving averages.

### Phase 4: Preprocessing & Inprocessing
- **Goal:** Shrink the formula before and during search (often a 5×–50× speedup on industrial/crafted benchmarks).
- **Design:**
  - **Bounded Variable Elimination (BVE)** with witness/model reconstruction stack so `Model()` remains valid for eliminated variables.
  - **Vivification** (shortening clauses via temporary assumption propagation).
  - **Subsumption & self-subsuming resolution** (building on the prototypes in [preprocess.go](file:///Users/anthonyquizon/Development/coding/gophersat/solver/preprocess.go)).
  - **Failed literal probing & equivalent literal substitution (ELS)**.

### Phase 5: Specialized SIMD / Bit-Parallel Engines
- Standard 2-watched-literal BCP is latency-bound on indirect `litVal[lits[k]]` gathers, so SIMD does not accelerate the inner watcher loop.
- Where SIMD / SWAR *does* help:
  - **Bit-parallel SAT sweeping / simulation:** Simulate 64 or 256 random assignments in parallel (`uint64` or NEON/AVX2) to detect equivalent literals.
  - **Bit-parallel local search:** Run 64+ WalkSAT/ProbSAT trials in parallel to feed target phases into CDCL.
  - **SIMD XOR Gaussian elimination:** For parity-heavy cryptographic instances (e.g., `vmpc_24.cnf`).

## 4. Expected Ceiling in Go
With a zero-GC `[]uint32` arena, VMTF, tiered clause management, and inprocessing, `gophersat` can reach modern CDCL performance (competitive with MiniSat/Glucose and within ~1.5×–3× of CaDiCaL/Kissat on many benchmarks). Closing the final ~1.5×–2× gap against hand-tuned C/C++ with PGO/LTO and manual hardware prefetching (`__builtin_prefetch`) is harder in Go due to bounds checks and runtime/compiler differences.
