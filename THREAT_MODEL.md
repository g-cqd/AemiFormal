# Threat model

AemiFormal is a set of pure-Swift checkers (SMT-LIB / SAT, a Lean 4 kernel, TLA+ / PlusCal / TLAPS, TLC, IC3) used as
a verification oracle: `aformal` decides whether a file the caller does not trust is a valid proof, a satisfiable
script or a correct model. The adversary is whoever wrote that file; the worst outcome is not a crash but a *wrong
accept* (a false theorem, `False`, a vacuous TLAPS proof, an unsound UNSAT). Everything read from a file, a pipe or
an export is untrusted. The runner, the toolchain and the `aformal` binary are trusted. External references
(`tla2tools.jar`, Z3, `lean`) are used only by the opt-in differential oracle jobs, never to decide a verdict.

## Inputs

| Input | Source | Trust | Limit | Tests |
|---|---|---|---|---|
| Lean 4 `.olean` module | caller / pull request | untrusted | header, relocations and every object offset are bounds-checked; a declaration budget (`--max-nodes`, `--max-steps`) ends the run with an error, never a trap | `rejects hostile/truncated olean files and out-of-bounds relocations`, `decodes valid v2 olean header, compacted objects, Name, and ModuleData` |
| Lean `lean4export` NDJSON / text export | caller / pull request | untrusted | one JSON object per line, duplicate `in`/`il`/`ie` indices and unknown tags are errors with the line number; 100M-line streaming with proof reclamation | `reports exact line number on malformed NDJSON`, `rejects two comma-separated JSON objects on a single NDJSON line` |
| Declarations inside an export (types, recursors, rules, names, axioms) | caller / pull request | untrusted | admitted in order (no forward or self reference), recursors re-derived and compared with `isDefEq`, names compared by exact UTF-8 bytes (`LeanExactName`), axioms reported and gated by `--allow-axiom` | `F04: rejects self-referential and forward-referenced declarations across serial, parallel, and streaming`, `F14: pins standard axiom types, pins Quot types, and rejects forged recursors`, `recursor shape check rejects forged recursor whose major premise inhabits the wrong inductive`, `rejects unsound large elimination from multi-constructor Prop inductive (Or-into-Type exploit)`, `rejects non-strictly-positive inductive (Bad : Type | mk : (Bad -> False) -> Bad)`, `L2: safe theorem depending on unsafe/partial declaration is rejected`, `NFC and NFD spellings are distinct byte-exact names` |
| Names as Swift `String` | every Lean input | untrusted | Swift `==` is Unicode canonical equivalence, so `"Pé" == "Pe\u{0301}"`; every comparison of two names goes through `leanExactStringEquals` / `LeanExactName`, enforced by a source scan that fails the build | `no raw String ==/!= between two name values in LeanKernel` |
| SMT-LIB 2 script | caller / pull request | untrusted | flat-arena parser, no recursion, 500 000 node cap for `smt-check`, bit-vector widths bounded, a script without `(check-sat)` is rejected | `RT-6 & RT-7: huge BitVec widths and negative extend indices are rejected`, `H1: checkCertified and checkModel reject scripts without (check-sat) instead of defaulting to UNSAT`, `F13: SMT-LIB string literals with parentheses and escaped quotes never inject commands` |
| UNSAT certificates (RUP) | produced by the solver | untrusted until checked | every UNSAT used as a proof is replayed by an independent RUP checker | `SMTSolver.checkCertified emits independently RUP-verified UNSAT proof certificates`, `H2 & note n2: RUPChecker handles duplicate literals in clauses and certifies 64-bit signed arithmetic VCs` |
| TLA+ / PlusCal module and TLAPS proof | caller / pull request | untrusted | iterative parser and bytecode compiler (no depth cap, linear), a theorem over `Z` needs a finite sound interval for every variable or is refused, wraparound counterexamples are reported inconclusive | `F05: TLAPS rejects missing QED in subproof, missing top-level QED, and unclosed SUFFICES subproof`, `F15: TLAPS and Symbolic reject wraparound/domain-bound theorems and implement floor div/mod`, `RT-SYM1, RT-SYM2, RT-TLAPS1: rejects .or overflow suppression and unbounded Z integer theorems`, `RT2-TLAPS1 & RT2-SYM1: finite-range premise/Init vacuity cannot prove FALSE over Z` |
| TLC state store and checkpoints | previous runs | partly trusted | checksummed; a corrupted or truncated checkpoint is rejected and the run restarts | `Corrupted or truncated checkpoint bytes are rejected by checksum` |
| Command-line paths and options | CI / developer | untrusted | resource options are capped; unknown options exit with a usage error | `Bogus theorem is rejected with a concrete counterexample` |
| Runner, toolchain, `aformal` binary | CI image | trusted | — | |

## Trust boundaries

- **File → parser.** Parsers are iterative over a flat arena, bounded in memory and steps, and return an error
  with a position on malformed input; none traps on any byte sequence.
- **Parser → kernel.** The Lean kernel admits a declaration only after every earlier declaration it names was admitted
  and checked; recursors, constructors, large elimination, positivity, universe levels and K-eligibility are
  re-derived from the inductive, never trusted from the export.
- **Solver → verdict.** A SAT answer is a model replayed against the script; an UNSAT answer used as a proof carries a
  RUP certificate checked separately.
- **Verdict → caller.** A bounded or finite-width result (BMC depth, 16-bit wraparound, IC3 cube cap) is reported as
  `INCONCLUSIVE` or `boundedSafe`, never as a proof.

## Residual risks

- Kernel soundness evidence is test-based (mutation corpora, a differential oracle against Lean's own `Kernel.isDefEq`,
  the name-comparison scan); there is no machine-checked link from the Swift code to a Lean specification.
- TLC, TLAPS and the symbolic checker were compared with hand-written semantics probes, not with `tla2tools.jar` or
  `tlapm`.
- `.olean` replay covers public definitions, inductives and recursors; theorem bodies Lean stores in `.olean.private`
  are checked only through `lean4export`.
