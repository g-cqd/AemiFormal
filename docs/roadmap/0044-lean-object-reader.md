---
status: done
phase: lean
milestone: M5
target: LeanKernel
blocked-by: ["0033", "0043"]
date: 2026-12-10
---

# 0044 — Lean object reader (.olean and .ir)

Safe, bounds-checked, strictly iterative reader for Lean 4 v2 `.olean` and `.ir` compacted regions (`Sources/LeanKernel/LeanOLeanReader*.swift`), matching Lean 4.21.0 `src/library/module.cpp`, `src/runtime/compact.cpp`, and `src/Lean/{Level,Expr,Declaration}.lean`.

- Header validation: packed 88-byte header + 8-byte root pointer, safe relocation `offset = ptr - base_addr` with alignment and EOF bounds checks (zero `mmap`, zero unsafe pointer dereferencing).
- Full iterative object & declaration decoding: `LeanCtor`, `LeanArray`, `LeanString`, `Lean.Name`, `Nat` (unboxed scalar + MPZ bignum tag 250), `List`, `Level`, `Expr`, `Literal`, and all 8 `ConstantInfo` variants into `LeanEnvironment` with DAG memoization.
- CLI & auto-detection: `aemiformal olean-inspect <file.olean> [--load] [--json]` and `"olean"` magic-byte dispatch inside `LeanExportParser.parse(bytes:)` / `aemiformal lean-check`.
- Continuously exercised in `.github/workflows/lean-proofs.yml` against real Lean 4.21.0-compiled `AemiFormalSpec.olean` and `Init/Prelude.olean`.
