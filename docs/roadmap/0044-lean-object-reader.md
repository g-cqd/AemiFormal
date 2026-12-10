---
status: in-progress
phase: lean
milestone: M5
target: LeanKernel
blocked-by: ["0033", "0043"]
date: 2026-12-10
---

# 0044 — Lean object reader (.olean and .ir)

Safe, bounds-checked, strictly iterative reader for Lean 4 v2 `.olean` and `.ir` compacted regions (`Sources/LeanKernel/LeanOLeanReader.swift`), matching Lean 4.21.0 `src/library/module.cpp` and `src/runtime/compact.cpp`.

**Probed & verified against Lean 4.21.0 source:**
- Header layout: packed 88 bytes (`"olean"` 5B + `version=2` 1B + `flags` 1B where bit 0 = GMP bignums + `lean_version` 33B + `githash` 40B + `base_addr` 8B), followed at byte 88 by the 8-byte root `object_offset`.
- Relocation: all pointers are relocated safely via `offset = ptr - base_addr` (checked `96 <= offset < fileCount`, 8-byte aligned, odd values = unboxed scalars `word >> 1`), requiring no `mmap` at `base_addr` and zero unsafe pointer dereferencing.
- Implemented: header validation, compacted-region bounds checks, `LeanCtor` / `LeanArray` / `LeanString` / `Lean.Name` / `ModuleData` decoding, and `aemiformal olean-inspect <file.olean> [--json]`.
- Remaining for full completion: decoding `ConstantInfo` / `Expr` / `Level` objects directly from `.olean` `ModuleData.constants` into `LeanEnvironment` (bypassing `lean4export`).
