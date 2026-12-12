---- MODULE FingerprintSet ----
EXTENDS Naturals
VARIABLES capacity, count, probes
Init == capacity = 4 /\ count = 0 /\ probes = 0
Insert ==
    /\ count < capacity
    /\ count' = count + 1
    /\ probes' = (probes + 1) % capacity
    /\ capacity' = capacity
Grow ==
    /\ count = capacity
    /\ capacity < 16
    /\ capacity' = capacity * 2
    /\ count' = count
    /\ probes' = 0
Stutter ==
    /\ capacity = 16
    /\ count = capacity
    /\ UNCHANGED << capacity, count, probes >>
Next == Insert \/ Grow \/ Stutter
Safe ==
    /\ capacity >= 4
    /\ count >= 0
    /\ count <= capacity
    /\ probes >= 0
    /\ probes < capacity
====
