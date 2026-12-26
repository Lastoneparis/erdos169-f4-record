module

public import Record.Estimate
public import Record.Data

@[expose] public section

namespace Record
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000
theorem part0 : evalW 2 fw = 387580280728108362406 := by decide +kernel
theorem part1 : evalW 3 fg = 203711775533119248983 := by decide +kernel
theorem part2 : evalW 2 (fun x => fg x+3) = 147316719335825285561 := by decide +kernel
theorem part3 : total fw (extra items) = 423751627759467817 := by decide +kernel
theorem part4 : total (fun x => fw x+1) table.deletions = 279826638502195189 := by decide +kernel
end Record
