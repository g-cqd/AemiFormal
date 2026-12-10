---
status: in-progress
phase: shared
milestone: M1
priority: P1
target: Proofs
blocked-by: ["0020", "0046"]
date: 2026-12-10
---

# 0047 — Acyclic self-verification and prior-release bootstrap

Keep the family dependency graph strictly acyclic: `Aemi` -> `AemiJSON` -> `AemiFormal` -> `fcheck`.

- `AemiFormal` never declares a SwiftPM dependency on `fcheck`; its source annotations use zero-dependency `/// @fc:spec` and `/// @fc:proof` comments.
- CI checks `AemiFormal` using the previously released `fcheck` binary (stage-0 bootstrap) plus upstream Lean 4 (`lake build --wfail` + `CollectAxioms` on `Proofs/AemiFormalSpec`), preventing both package cycles and self-certification blind spots.
- `fcheck` verifies itself both in-tree (`fcheck verify` + `fcheck proofs --verify-smt --strict`) and independently via upstream Lean 4 (`Proofs/FCheckSpec`), while pinning `AemiFormal` at a prior released tag/revision before cutting its own release.

**Priority order:**
1. Expand `/// @fc:spec` + Lean 4 `bv_decide` coverage across `FormalKernels`, `FormalSupport`, `LeanKernel`, and `TLC` (currently 16/16 proved, 0 `sorryAx`).
2. Add a CI bootstrap job pulling the previous released `fcheck` tag to run `fcheck verify --check-generated` and `fcheck proofs --verify-smt --strict` on `AemiFormal`.
3. Add a differential CI benchmark comparing `aemiformal lean-check` against upstream `leanchecker` / `nanoda_lib` on real `lean4export` v3.1.0 `Init` exports (before `0044-lean-object-reader` and `0045-lean-hosted-elaborator`).
