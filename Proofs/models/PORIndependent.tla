---- MODULE PORIndependent ----
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
StepA == a < 3 /\ a' = a + 1 /\ UNCHANGED << b, c >>
StepB == b < 3 /\ b' = b + 1 /\ UNCHANGED << a, c >>
StepC == c < 3 /\ c' = c + 1 /\ UNCHANGED << a, b >>
Stutter == a = 3 /\ b = 3 /\ c = 3 /\ UNCHANGED << a, b, c >>
Next == StepA \/ StepB \/ StepC \/ Stutter
Safe == a >= 0 /\ a <= 3 /\ b >= 0 /\ b <= 3 /\ c >= 0 /\ c <= 3
====
