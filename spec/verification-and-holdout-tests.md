# Verification, Benchmarking, and Holdout Tests

SAT solver heuristics are highly sensitive to minor tie-breaking and scheduling changes. A modification that speeds up a few benchmarks can silently regress others or introduce subtle soundness bugs. Every optimization step must follow strict correctness and evaluation discipline.

## 1. Correctness Invariants

Unit tests alone are not sufficient when changing clause representations, backtracking, or inprocessing. Every solver change should be validated with:

1. **Model Verification (SAT):**
   - For every `Sat` result, evaluate the returned `s.Model()` against **every clause in the original unmodified CNF/PB problem** (never against the simplified/inprocessed copy).
2. **Proof Verification (UNSAT):**
   - Enable `s.Certified = true` and verify the emitted RUP/DRAT proof against the original CNF using an external proof checker (such as `drat-trim`).
   - Any inprocessing pass (BVE, vivification, subsumption) must emit valid DRAT deletion/addition steps when `Certified` is true.
3. **Differential / Fuzz Testing:**
   - Generate random and structured CNFs (e.g., with `cnfgen` or a Go fuzz target `FuzzSolve`) and compare `gophersat`'s `Sat`/`Unsat` verdict against a reference solver or model/DRAT checker.

## 2. Benchmark Discipline (Avoiding Heuristic Overfitting)

- **Separate tuning set vs. holdout set:** Never evaluate a heuristic change solely on the benchmarks used to tune it.
- **Measure PAR-2 (Penalized Average Runtime):** Use a fixed per-instance timeout `T` (e.g., 10s or 60s); solved instances score their actual runtime, and timeouts score `2 * T`.
- **Track solver-internal counters alongside wall-clock time:** Compare `Stats.NbConflicts`, `Stats.NbDecisions`, and propagations/sec (`propagations / time`).
  - If wall-clock time improves *only* because `NbConflicts` dropped on 1–2 instances while propagations/sec stayed flat, the change is a heuristic lottery ticket, not a systems win.
  - Pure systems optimizations (like `litVal`, `learnSeen` stamps, or an arena) should preserve `NbConflicts` / `NbDecisions` identically while increasing propagations/sec.

## 3. Translating & Importing Tests from Other Projects

`gophersat` is MIT-licensed ([LICENSE](file:///Users/anthonyquizon/Development/coding/gophersat/LICENSE)), which is compatible with MIT-licensed SAT solvers such as **CaDiCaL**, **Kissat**, and **MiniSat**.

### Directly Reusable (No Translation Needed)
- **DIMACS CNF (`.cnf`) and OPB (`.opb`) suites:**
  - Regression, fuzz, and corner-case `.cnf` files from CaDiCaL (`test/cnf/`), Kissat (`test/cnf/`), SATLIB, and SAT Competition archives can be parsed directly by `solver.ParseCNF`.
  - Add curated holdout suites under a dedicated directory (e.g., `solver/testdata/holdout/` or behind a build tag like `//go:build holdout` so `go test ./...` stays fast in CI).

### Translatable Behavioral Tests
- **Incremental & Assumption Tests (IPASIR / CaDiCaL `test/api/`):**
  - Tests exercising `Assume`, `AppendClause`, `Enumerate`, `CountModels`, `Minimize`, `Optimal`, and `CuttingPlanes` can be translated from C/C++ API tests into Go table-driven tests in `solver/`.
- **Edge-Case Regression Tests:**
  - Empty clauses, unit-only formulas, tautological clauses, duplicate literals in a clause, `newVar` growth after `New()`, and repeated `Solve()` calls after `AppendClause` should be covered explicitly before implementing inprocessing or arena compaction.
