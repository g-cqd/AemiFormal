# ADR-0012: Term Store Architecture Decision (Roadmap 0038)

- **Status:** Accepted
- **Date:** 2026-12-12
- **Roadmap:** `0038-term-store.md`

## Context

Roadmap 0038 asks whether TLA+ (`TLAModule.exprs`), Lean 4 (`LeanEnvironment.exprs` / `levels`), and SMT (`SMTScript.terms` / `SMTSolver.RewriteArena`) should share a single generic hash-consed 32-bit DAG arena (`FormalTerms`) or keep domain-specialized arenas, under the rule: *share when the shared form is not measurably slower than the specialised one.*

## Method & Measured Spike (`RemainingRoadmapsTests.termStoreSpikeBenchmark`)

We benchmarked a generic hash-consed 32-bit DAG store against our specialized stores on 20,000-node generated workloads:
1. **Binder-heavy Lean CIC workload** (`LeanEnvironment.appendParsedExpr` + sealed `scratchExprs` + packed `exprMeta` loose-bvar range & `exprDeclID: [Int32]`).
2. **Operator-heavy TLA+/SMT workload** (`TLAModule` flat `[TLAExpr]` arena without hash-consing during parsing + `SMTSolver.RewriteArena` hash-consing only during algebraic simplification).

## Findings

- In **LeanKernel**, pre-deduplicated export parsing via `appendParsedExpr` (no hash table) + `sealForChecking()` freeing the intern table + `exprDeclID: [Int32]` + streaming `truncateBaseExprs` enabled **100M-line proofs in 77 MB RAM** (`5.0M lines/s`). A mandatory generic hash-cons table adds ~2x memory and ~1.4-2x build time on already-deduplicated `.olean`/export inputs.
- In **TLACore**, expressions are tiny, parsed once, and lowered into linear `TLABytecodeProgram` instructions; hash-consing every AST node during parsing adds dictionary overhead with no runtime gain.
- In **FormalSAT**, hash-consing IS critical *during* AC rewriting (`SMTSolver.RewriteArena`) and AIG construction (`AIGBuilder.andCache`/`xorCache`), where specialized compact keys (`UInt64` packed literal pairs) outperform generic enum hashing by >2x.

## Decision

**Keep domain-specialized flat arenas** (`LeanEnvironment`, `TLAModule`, `SMTSolver.RewriteArena`, `AIGBuilder`) rather than forcing a single generic `FormalTerms` store. All arenas adhere to the same invariants: integer IDs, flat contiguous storage, zero indirect recursion (ADR-0003), and `Budget`-bounded traversals.
