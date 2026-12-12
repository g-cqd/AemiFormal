---- MODULE InductiveBudget ----
VARIABLES used, limit

Init == used = 0 /\ limit >= 1 /\ limit <= 50
Next == used < limit /\ used' = used + 1 /\ limit' = limit
Safe == used >= 0 /\ used <= limit /\ limit >= 1 /\ limit <= 50

THEOREM BudgetSafety == (Init => Safe) /\ ((Safe /\ Next) => (used' >= 0 /\ used' <= limit' /\ limit' >= 1 /\ limit' <= 50))
PROOF
  <1>1. Init => Safe BY DEF Init, Safe
  <1>2. (Safe /\ Next) => (used' >= 0 /\ used' <= limit' /\ limit' >= 1 /\ limit' <= 50) BY DEF Safe, Next
  <1>3. QED BY <1>1, <1>2
====
