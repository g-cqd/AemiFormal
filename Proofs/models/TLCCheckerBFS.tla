---- MODULE TLCCheckerBFS ----
EXTENDS Naturals
VARIABLES head, total, checkpoints, resumed
Init == head = 0 /\ total = 1 /\ checkpoints = 0 /\ resumed = 0
ExpandNew ==
    /\ head < total
    /\ total < 6
    /\ head' = head + 1
    /\ total' = total + 1
    /\ UNCHANGED << checkpoints, resumed >>
ExpandSeen ==
    /\ head < total
    /\ head' = head + 1
    /\ UNCHANGED << total, checkpoints, resumed >>
SaveCheckpoint ==
    /\ checkpoints < 2
    /\ checkpoints' = checkpoints + 1
    /\ UNCHANGED << head, total, resumed >>
ResumeCheckpoint ==
    /\ resumed < checkpoints
    /\ resumed' = resumed + 1
    /\ UNCHANGED << head, total, checkpoints >>
Done ==
    /\ head = total
    /\ UNCHANGED << head, total, checkpoints, resumed >>
Next == ExpandNew \/ ExpandSeen \/ SaveCheckpoint \/ ResumeCheckpoint \/ Done
Safe ==
    /\ head >= 0
    /\ total >= 1
    /\ total <= 6
    /\ head <= total
    /\ checkpoints >= 0
    /\ checkpoints <= 2
    /\ resumed >= 0
    /\ resumed <= checkpoints
====
