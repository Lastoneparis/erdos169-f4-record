module

public import K3.Data

@[expose] public section

/-!
# Erdős #169: `f(3) > 3.0254574`
-/

open scoped ENNReal
open Erdos169

namespace K3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem alphabet_ok : alphabet.all levelB = true := by decide +kernel

theorem blocks_ok : okB alphabet blocks = true := by decide +kernel

theorem blocks_lb : totLB blocks = expectedLB := by decide +kernel

theorem alphabet_good : ∀ p ∈ alphabet, LevelOK p := by
  intro p hp
  exact levelB_sound (List.all_eq_true.1 alphabet_ok p hp)

/-- The witness: the 45 glued blocks (toomasb's base set and 18 blocks, then 26 more blocks). -/
def witness : Finset ℕ := build blocks

theorem witness_pos : 0 ∉ witness := fun h =>
  absurd (build_range alphabet_good blocks blocks_ok 0 h).1 (by norm_num)

theorem witness_free : NoThree (witness : Set ℕ) := by
  intro a d ha hb hc
  have := build_free alphabet_good blocks blocks_ok a ha (a + d) hb (a + 2 * d) hc (by ring)
  omega

theorem witness_bound : (30254574 : ℝ) / 10000000 < recip witness := by
  have h := build_sum alphabet_good blocks blocks_ok
  rw [blocks_lb] at h
  refine lt_of_lt_of_le ?_ h
  unfold expectedLB Q
  norm_num

/-- **Erdős #169, `f(3) > 3.0254574`.** -/
theorem f3_lower : ENNReal.ofReal ((30254574 : ℝ) / 10000000) < f 3 :=
  strict_lower (by norm_num) witness_pos witness_free witness_bound

end K3
