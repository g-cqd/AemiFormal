---
status: done
phase: shared
milestone: M1
priority: P1
target: Proofs
blocked-by: ["0020", "0046"]
date: 2026-12-10
---

# 0047 — Acyclic self-verification and prior-release bootstrap

The family dependency graph stays strictly acyclic: `Aemi` -> `AemiJSON` -> `AemiFormal` -> `fcheck`.

- `AemiFormal` has zero SwiftPM dependency on `fcheck`; its 16 proved functions use zero-dependency `/// @fc:spec` and `/// @fc:proof` annotations.
- `.github/workflows/lean-proofs.yml` runs three independent gates on every push:
  1. **Upstream Lean 4.21.0 Kernel Check** (`lake build --wfail` + `CollectAxioms`, 16/16 theorems with 0 `sorryAx`) and Lean 4.21.0 C++ `addDeclCore` replay timing on `Init.Prelude` and `Init.Core`.
  2. **Native `.olean` Reader & Multi-Module CIC Check** (`aemiformal` Swift 6.4 decoding `AemiFormalSpec.olean` and independently type-checking `Init.Prelude` + all 6 modules of `Init.Core`).
  3. **Stage-0 Prior-Release `fcheck v0.8.0` Bootstrap** (SHA-256-pinned released Linux binary running `fcheck check`, `fcheck verify --check-generated`, and `fcheck proofs --verify-smt --strict --receipt`).
- `fcheck` self-verifies its own 6 core invariants in-tree and via upstream Lean 4.21.0 (`.github/workflows/lean-proofs.yml`), while pinning `AemiFormal` strictly before cutting each release tag.
