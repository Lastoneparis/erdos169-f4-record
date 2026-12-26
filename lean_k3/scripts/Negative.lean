import K3
open K3
-- negative controls: each of these must be accepted (the checker rejects bad input)
example : okB alphabet [⟨0, [], [0, 1, 2], 0⟩] = false := by decide +kernel     -- T contains a 3-AP
example : okB alphabet [⟨20, [], [0, 1], 0⟩, blk0] = false := by decide +kernel  -- X too small to glue
example : levelB (275, [0, 1, 2]) = false := by decide +kernel                  -- not strictly 3-AP-free
example : okB alphabet [⟨0, [(7, [0, 1])], [0, 1], 0⟩] = false := by decide +kernel  -- level not in the checked alphabet
-- this one must FAIL (wrong value)
theorem bad : totLB blocks = expectedLB + 1 := by decide +kernel
