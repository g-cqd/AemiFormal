# TLA+ Expression Semantics, Level Rules & Error Reference (Roadmap 0003)

This document records the denotation, TLA+ level rules, and error cases implemented across `TLACore` and `TLC`, verified by executable conformance tests in `Tests/AemiFormalTests/RemainingRoadmapsTests.swift`.

## 1. TLA+ Level Hierarchy

| Level | Name | Allowed Constructs |
|---:|---|---|
| `0` | Constant | Literals (`TRUE`, `FALSE`, integers, strings), `CONSTANT` symbols, pure constant operators |
| `1` | State | Level 0 + unprimed `VARIABLE` references; valid in `Init`, `INVARIANT`, `CONSTRAINT`, `VIEW` |
| `2` | Action | Level 1 + primed variables (`x'`), `UNCHANGED`; valid in `Next`, `[A]_v` |
| `3` | Temporal | Level 2 + `[]`, `<>`, `WF_v(A)`, `SF_v(A)`; valid in `PROPERTY` |

`TLALevelChecker` rejects primed variables or `UNCHANGED` inside `Init` or state invariants.

## 2. Expression Forms & Worked Denotations

| Form | Example | Evaluated Result | Error Case |
|---|---|---|---|
| Boolean literal | `TRUE /\ ~FALSE` | `TRUE` | Non-boolean operand to `~`, `/\`, `\/`, `=>` |
| Integer arithmetic | `(7 \div 2) + (7 % 2)` | `4` | Division/modulo by `0`; signed 64-bit overflow |
| Comparison | `3 < 5 /\ 5 # 4` | `TRUE` | Ordering `<`/`<=` on non-integers |
| Short-circuit logic | `(0 # 0) /\ (1 \div 0 = 0)` | `FALSE` (RHS skipped) | Non-boolean LHS |
| Conditional | `IF 2 < 3 THEN 10 ELSE 20` | `10` | Non-boolean condition |
| `LET ... IN` | `LET a == 3 IN a * a` | `9` | Cyclic zero-arg definition |
| `CASE` | `CASE 1=2 -> 0 [] 2=2 -> 7 [] OTHER -> 9` | `7` | No arm matches & no `OTHER` |
| Finite set & ops | `{1, 2} \cup {2, 3}`, `{1,2} \cap {2,3}`, `{1,2} \ {2}` | `{1, 2, 3}`, `{2}`, `{1}` | Non-set operand |
| Range & membership | `3 \in 1..5`, `{x \in 1..4 : x % 2 = 0}` | `TRUE`, `{2, 4}` | Non-integer range bounds; non-set domain |
| Quantifiers | `\E x \in 1..3 : x = 2`, `\A x \in 1..3 : x > 0` | `TRUE`, `TRUE` | Non-set domain; non-boolean body |
| `CHOOSE` | `CHOOSE x \in {3, 1, 2} : x > 1` | `2` (canonical least match) | Empty domain or no element satisfies predicate |
| Tuple / Sequence | `Head(<<10, 20>>)`, `Len(<<10, 20>>)`, `Append(<<1>>, 2)` | `10`, `2`, `<<1, 2>>` | `Head`/`Tail` on `<<>>`; out-of-bounds 1-based index |
| Record | `[a |-> 1, b |-> 2].b` | `2` | Missing field name |
| Function & `EXCEPT` | `[[x \in 1..2 |-> x + 1] EXCEPT ![1] = 9][1]` | `9` | Key outside `DOMAIN f` |
| `DOMAIN`, `UNION`, `SUBSET`, `Cardinality` | `Cardinality(SUBSET {1, 2})` | `4` | Non-set/non-function operand |
| `UNCHANGED` | `UNCHANGED <<x, y>>` | `x' = x /\ y' = y` | Undeclared variable or unprimed context |
