# AemiFormal

Pure-Swift 6 formal verification, model checking, SMT solving, and Lean 4 proof-checking toolkit for macOS and Linux.

## Highlights

- **Zero recursion & strict memory safety:** Built in Swift 6 language mode with `.strictMemorySafety()`, warnings-as-errors, typed `throws(E)`, and `InternalImportsByDefault`. Every parser, evaluator, checker, and solver is strictly iterative and bounded by an explicit `Budget` (ADR-0003).
- **100M-line & 100M-state scale:** Streams multi-gigabyte Lean 4 proof exports in bounded RAM (`aformal lean-check --stream`), runs compiled dense-slot explicit-state TLA+ BFS with inline `SIMD16<UInt8>` `FingerprintSet`, frontier-only BFS (`--frontier-only`), and mmap-backed disk spilling (`--disk-spill`).
- **Pure-Swift, zero-Z3 self-verification:** Verifies its own 35 SMT-LIB 2 & Lean 4 contracts, TLA+ / PlusCal / TLAPS / IC3 self-models, and Lean 4 `.olean` definitions/inductives/recursors plus full `lean4export` NDJSON theorem proofs in CI with pinned `fcheck` and zero external Z3 binary.
- **Scope, stated plainly:** `fcheck verify` proves properties of a *model of a Swift subset* (value semantics, no class aliasing, no concurrency), not of the compiled program, and refuses unsupported constructs; general Swift parsing uses the recursive `swift-syntax` parser behind a 32 MB worker stack and an O(N) byte pre-scan, while `fcheck verify` (`--engine auto`, default since `fcheck v0.12.21`) routes files beyond `swift-syntax`'s scan limits to the iterative, non-recursive linear-time `DeepEngine` (single-expression integer/Bool `@Spec` functions at arbitrary nesting depth, failing closed outside that subset). Kernel soundness evidence is test-based (mutation corpora, differential oracles against Lean's own kernel, a static name-comparison guard), not a machine-checked link to a Lean specification.

## Libraries

| Layer | Target | Role |
|---|---|---|
| Kernels | `FormalKernels` | Portable 128-bit hashing (`Fingerprint128`), inline SIMD16 `FingerprintSet`, SIMD `ByteScanner`, Tarjan SCC |
| Support | `FormalSupport` | Explicit `Budget` / `LimitError`, `SourceMap`, `ByteRange`, `Diagnostic` |
| Infrastructure | `FormalStore` | Versioned CRC32C `FormalContainer` (`AFST` v1), `WritableFileMap`, `DiskFingerprintSet` |
| Infrastructure | `FormalPretty` | Non-recursive Wadler/Lindig width-aware pretty printer (`PrettyDoc`, `PrettyRenderer`) |
| Infrastructure | `FormalParsing` | Overlapping-interval `PrecedenceTable`, flat `SyntaxTape`, error-recovering `FormalParsingKit` |
| Solvers | `FormalSAT` | Iterative CDCL SAT solver (flat clause arena, 8-byte binary watches, LBD/`reduceDB`, vivification, watched-literal RUP), sort-checked `QF_BV` / `QF_ABV` / `QF_UF` SMT-LIB 2 solver with two-way array extensionality |
| TLA+ | `TLACore` | Non-recursive TLA+ lexer, parser (`CHOOSE`, `LET`, `CASE`, `EXCEPT`, `INSTANCE`), level checker, `.cfg` parser |
| TLA+ | `TLC` | Compiled dense-slot & bytecode VM (`TLABytecodeVM`), sequential/parallel/frontier-only/disk-spilled BFS, Tarjan liveness, symmetry, checkpoints, ample-set POR, Assume-Guarantee |
| TLA+ | `Symbolic` | Bounded Model Checking (BMC), 1-step & k-induction, iterative IC3/PDR, parameterized N-process `SymbolicCountingAbstraction` |
| TLA+ | `PlusCal` | Iterative C-syntax & P-syntax PlusCal parser and TLA+ translator |
| TLA+ | `TLAPS` | Structured `<level>name.` proof parser and sequential/parallel SMT obligation discharger |
| Lean 4 | `LeanKernel` | Independent CIC type checker, native `.olean` binary loader, NDJSON & 100M-line streaming classic export verifier, arbitrary-precision `BigNat` |
| Lean 4 | `LeanRuntime`, `LeanIR`, `LeanHost` | Iterative Lean 4 IR interpreter (TCO, closures, join points), heap/primitives, native Swift override differential verification |
| Ecosystem | `FormalPlugin`, `FormalLSP`, `FormalOracle` | Pluggable verification tool registry (`aformal.*`), JSON-RPC 2.0 stdio LSP server, Java TLC/SANY/Z3 differential oracle harness |

## CLI (`aformal`)

```sh
swift build -c release --product aformal

aformal tlc <spec.tla> <spec.cfg> [--workers N] [--frontier-only] [--disk-spill <dir>] [--no-deadlock]
aformal symbolic <spec.tla> [--mode bmc|inductive|kinduction|ic3] [--inv Inv] [--width 16]
aformal pluscal <spec.pcal> [--check --inv Inv]
aformal tlaps <proof.tla> [--bits 16]
aformal smt-check <script.smt2>
aformal lean-check <module.olean|export> [--olean-path <dir>] [--stream] [--workers N] [--json]
aformal olean-inspect <module.olean> [--load] [--json]
aformal oracle tlc <spec.tla> <spec.cfg> [--tla2tools <jar>]
aformal lsp
```

## Measured Benchmarks (macOS arm64, Release)

| Workload | Result |
|---|---|
| **Lean 4.21.0 `Init/Core.olean` + `SizeOf` + `Prelude`** (public defs/inductives/recursors; private theorem bodies are stored in `.olean.private` and verified via `lean4export` NDJSON) | `~0.25–0.35 s` (`--workers 4`) |

> Names (declarations, constructors, universe parameters) are compared by their exact UTF-8 bytes, so NFC and NFD spellings are distinct, as in Lean. Mutual inductive blocks load from `.olean` files (each member's recursor is attributed to its own inductive).
| **100,000,013-line (2.2 GB) Lean 4 export** (`--stream`) | `19.99 s` (`5.0M lines/s`), `77.2 MB` peak RSS |
| **TLC 1,048,576 states / 4,063,232 transitions** (4-counter 32⁴ grid, `--frontier-only`) | `~2.1 s` (`~490k states/s`), `~77 MB` peak RSS |
| **All 35 self-verification SMT-LIB 2 VCs** (`Proofs/smt/*.smt2`, 35 process launches) | `~0.4–0.5 s` total vs `~4.2–4.5 s` for Z3 5.3.1 (100% verdict agreement) |

## Trusted Computing Base & Scope (H9)

- **RUP Certificates (`checkCertified`)**: `RUPChecker` independently certifies propositional UNSAT of the bit-blasted Tseitin CNF against `CDCLSolver`. The SMT-LIB 2 lexer/parser, sort checker, pre-blasting rewriters, bit-blaster, and array/UF encoders remain inside the TCB.
- **Symbolic / TLAPS Integer Arithmetic**: TLA+ `Integers` arithmetic is encoded over signed `bitWidth`-bit two's-complement bit-vectors with explicit overflow obligations and TLA+ floor division/modulo; any reachable overflow under the inductive hypothesis or obligation premises fails closed (`.inconclusive` / `.failed`).
- **TLC Simulation & BMC**: `--simulate` and `--mode bmc` return explicit bounded-safe verdicts with non-zero exit code `2` and are never reported as exhaustive proofs.
- **LeanKernel**: Enforces declaration admission order, pins standard axiom and `Quot` primitive types, checks nested strict positivity, and isolates `unsafe`/`partial` declarations from safe theorems.

## Development

```sh
swift test
swift build -c release --product aformal
swift format lint --strict --recursive Sources Tests Package.swift
swiftlint lint --strict --config .swiftlint.yml
```

Architecture Decision Records live in `docs/adr/`; TLA+ expression semantics live in `docs/semantics/`.
