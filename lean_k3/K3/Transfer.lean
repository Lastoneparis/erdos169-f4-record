module

public import K3.Definitions

@[expose] public section

/-!
# From a finite 3-AP-free set of positive integers to a lower bound for `Erdos169.f 3`
-/

open scoped ENNReal
open Erdos169 Finset

namespace K3

/-- `NoThree s`: the only 3-term progression `a, a + d, a + 2d` in `s` has `d = 0`. -/
def NoThree (s : Set ℕ) : Prop :=
  ∀ a d : ℕ, a ∈ s → a+d ∈ s → a+2*d ∈ s → d = 0

/-- The reciprocal sum `∑ x ∈ s, 1 / x` of a finite set (no shift). -/
noncomputable def recip (s : Finset ℕ) : ℝ := ∑ x ∈ s, (x : ℝ)⁻¹

theorem free_of_noThree {s : Set ℕ} (h : NoThree s) :
    s.IsAPOfLengthFree (↑(3 : ℕ)) := by
  rintro t ht ⟨a,d,card,eq⟩
  have term (n : ℕ) (hn : n < 3) : a + n * d ∈ s := by
    apply ht
    rw [eq]
    exact ⟨n, by exact_mod_cast hn, by simp⟩
  have h0 := term 0 (by decide)
  have h1 := term 1 (by decide)
  have h2 := term 2 (by decide)
  simp only [zero_mul, add_zero, one_mul] at h0 h1 h2
  have hd := h a d h0 h1 h2
  subst d
  have et : t = {a} := by
    ext b
    rw [eq]
    constructor
    · rintro ⟨n, _, rfl⟩
      simp
    · intro hb
      exact ⟨0, by norm_num, by simpa using (Set.mem_singleton_iff.mp hb).symm⟩
  rw [← card, et]
  simp

theorem transfer (s : Finset ℕ) (h0 : 0 ∉ s) (free : NoThree (s : Set ℕ)) :
    ENNReal.ofReal (recip s) ≤ f 3 := by
  refine le_trans ?_ (reciprocalSum_le_f (A := (s : Set ℕ)) (by simpa using h0) (free_of_noThree free))
  unfold recip reciprocalSum
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  rw [Finset.tsum_subtype' s (fun n : ℕ => ((n : ℕ) : ℝ≥0∞)⁻¹)]
  apply le_of_eq
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx0 : x ≠ 0 := fun e => h0 (e ▸ hx)
  have hpos : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx0
  rw [ENNReal.ofReal_inv_of_pos hpos]
  simp

/-- A finite 3-AP-free set of positive integers with reciprocal sum above `b ≥ 0` gives `f 3 > b`. -/
theorem strict_lower {s : Finset ℕ} {b : ℝ} (hb : 0 ≤ b) (h0 : 0 ∉ s)
    (free : NoThree (s : Set ℕ)) (lower : b < recip s) :
    ENNReal.ofReal b < f 3 :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mpr lower) (transfer s h0 free)

end K3
