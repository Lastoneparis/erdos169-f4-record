module

public import K3.Transfer
public import Mathlib

@[expose] public section

/-!
# Digit blocks, the gluing lemma, and a certified lower bound for their reciprocal sums

A *block* is `X + 1 + E` where `E = D_0 + P_0 (D_1 + P_1 (⋯ + P_{m-1} T))`, the `D_i` are
strictly 3-AP-free sets of residues mod `P_i` and `T` is a 3-AP-free set of integers.
Blocks are glued with the gluing lemma; the reciprocal sum of each block is bounded from below
with Jensen's inequality on the pieces obtained by fixing the top digits, all in floored
integer arithmetic that the kernel evaluates.
-/

open Finset

namespace K3

abbrev Levels := List (ℕ × List ℕ)

/-- Elements of `D_0 + P_0 (D_1 + P_1 (⋯ + P_{m-1} T))`, levels listed lowest first. -/
def elems : Levels → List ℕ → Finset ℕ
  | [], T => T.toFinset
  | (P, D) :: L, T => (D.toFinset ×ˢ elems L T).image (fun p => p.1 + P * p.2)

/-- `S` contains no nontrivial 3-term progression. -/
def Free (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2 * y → x = z

/-! ## Decidable checks -/

def strictB (P : ℕ) (D : List ℕ) : Bool :=
  D.all fun a => D.all fun b => D.all fun c =>
    ((a + c) % P != (2 * b) % P) || (a == b && b == c)

def intB (T : List ℕ) : Bool :=
  T.all fun a => T.all fun b => T.all fun c => (a + c != 2 * b) || (a == c)

def levelB (p : ℕ × List ℕ) : Bool :=
  decide (0 < p.1) && p.2.all (fun d => decide (d < p.1)) && decide p.2.Nodup && strictB p.1 p.2

/-- A level is good: positive modulus, distinct digits below the modulus, strictly 3-AP-free. -/
def LevelOK (p : ℕ × List ℕ) : Prop :=
  0 < p.1 ∧ (∀ d ∈ p.2, d < p.1) ∧ p.2.Nodup ∧
    ∀ a ∈ p.2, ∀ b ∈ p.2, ∀ c ∈ p.2, (a + c) % p.1 = (2 * b) % p.1 → a = b ∧ b = c

theorem levelB_sound {p : ℕ × List ℕ} (h : levelB p = true) : LevelOK p := by
  simp only [levelB, strictB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun a ha b hb c hc e => ?_⟩
  have := h4 a ha b hb c hc
  simpa [e] using this

theorem intB_sound {T : List ℕ} (h : intB T = true) {a b c : ℕ} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (e : a + c = 2 * b) : a = c := by
  simp only [intB, List.all_eq_true] at h
  have := h a ha b hb c hc
  simpa [e] using this

/-! ## 3-AP-freeness of a block (digit lemma) -/

theorem elems_free : ∀ (L : Levels) (T : List ℕ), (∀ p ∈ L, LevelOK p) → intB T = true →
    Free (elems L T)
  | [], T, _, hT => by
    intro x hx y hy z hz e
    simp only [elems, List.mem_toFinset] at hx hy hz
    exact intB_sound hT hx hy hz e
  | (P, D) :: L, T, hL, hT => by
    have ih := elems_free L T (fun p hp => hL p (List.mem_cons_of_mem _ hp)) hT
    obtain ⟨hP, -, -, hs⟩ := hL (P, D) List.mem_cons_self
    intro x hx y hy z hz e
    simp only [elems, mem_image, mem_product, List.mem_toFinset] at hx hy hz
    obtain ⟨⟨d1, r1⟩, ⟨hd1, hr1⟩, rfl⟩ := hx
    obtain ⟨⟨d2, r2⟩, ⟨hd2, hr2⟩, rfl⟩ := hy
    obtain ⟨⟨d3, r3⟩, ⟨hd3, hr3⟩, rfl⟩ := hz
    simp only at e hd1 hd2 hd3 hr1 hr2 hr3 ⊢
    have e2 : d1 + d3 + P * (r1 + r3) = 2 * d2 + P * (2 * r2) := by
      rw [mul_add, mul_left_comm P 2 r2]; omega
    have hmod : (d1 + d3) % P = (2 * d2) % P := by
      calc (d1 + d3) % P = (d1 + d3 + P * (r1 + r3)) % P := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = (2 * d2 + P * (2 * r2)) % P := by rw [e2]
        _ = (2 * d2) % P := Nat.add_mul_mod_self_left _ _ _
    obtain ⟨rfl, rfl⟩ := hs d1 hd1 d2 hd2 d3 hd3 hmod
    have e3 : P * (r1 + r3) = P * (2 * r2) := by omega
    have e4 : r1 + r3 = 2 * r2 := Nat.eq_of_mul_eq_mul_left hP e3
    rw [ih r1 hr1 r2 hr2 r3 hr3 e4]

/-! ## Upper bound of a block -/

def lmax : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (lmax l)

theorem le_lmax : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ lmax l
  | [], _, h => by simp at h
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_lmax h) (le_max_right _ _)

def top : Levels → List ℕ → ℕ
  | [], T => lmax T
  | (P, D) :: L, T => lmax D + P * top L T

theorem elems_le : ∀ (L : Levels) (T : List ℕ) (e : ℕ), e ∈ elems L T → e ≤ top L T
  | [], T, e, h => by
    simp only [elems, List.mem_toFinset] at h
    exact le_lmax h
  | (P, D) :: L, T, e, h => by
    simp only [elems, mem_image, mem_product, List.mem_toFinset] at h
    obtain ⟨⟨d, r⟩, ⟨hd, hr⟩, rfl⟩ := h
    have h1 := le_lmax hd
    have h2 := Nat.mul_le_mul_left P (elems_le L T r hr)
    simp only [top]
    omega

/-! ## Splitting a sum over a block -/

theorem digit_inj {P : ℕ} {D : List ℕ} (hlt : ∀ d ∈ D, d < P) (s : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + P * p.2) ↑(D.toFinset ×ˢ s) := by
  rintro ⟨a, r⟩ ha ⟨b, t⟩ hb e
  simp only [coe_product, Set.mem_prod, mem_coe, List.mem_toFinset] at ha hb
  simp only at e
  have ha' := hlt a ha.1
  have hb' := hlt b hb.1
  have hP : 0 < P := by omega
  have m1 : a = b := by
    have := congrArg (· % P) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
    exact this
  subst m1
  have : P * r = P * t := by omega
  rw [Nat.eq_of_mul_eq_mul_left hP this]

theorem sum_elems_cons {β : Type*} [AddCommMonoid β] (P : ℕ) (D : List ℕ) (L : Levels)
    (T : List ℕ) (hlt : ∀ d ∈ D, d < P) (g : ℕ → β) :
    ∑ e ∈ elems ((P, D) :: L) T, g e = ∑ r ∈ elems L T, ∑ d ∈ D.toFinset, g (d + P * r) := by
  rw [elems, sum_image (digit_inj hlt _), sum_product_right]

def prodP : Levels → ℕ
  | [] => 1
  | (P, _) :: L => P * prodP L

theorem sum_elems_append {β : Type*} [AddCommMonoid β] :
    ∀ (L1 L2 : Levels) (T : List ℕ), (∀ p ∈ L1, ∀ d ∈ p.2, d < p.1) → ∀ g : ℕ → β,
    ∑ e ∈ elems (L1 ++ L2) T, g e = ∑ h ∈ elems L2 T, ∑ a ∈ elems L1 [0], g (a + prodP L1 * h)
  | [], L2, T, _, g => by
    simp [elems, prodP]
  | (P, D) :: L1, L2, T, hlt, g => by
    have hD : ∀ d ∈ D, d < P := hlt (P, D) List.mem_cons_self
    have ih := sum_elems_append (β := β) L1 L2 T (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
    rw [List.cons_append, sum_elems_cons P D _ T hD, ih]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_elems_cons P D L1 [0] hD]
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
    congr 1
    simp only [prodP]
    ring

/-! ## Count and sum of the low part -/

def cnt0 : Levels → ℕ
  | [] => 1
  | (_, D) :: L => D.length * cnt0 L

def sm0 : Levels → ℕ
  | [] => 0
  | (P, D) :: L => cnt0 L * D.sum + D.length * P * sm0 L

theorem card_elems0 : ∀ L : Levels, (∀ p ∈ L, LevelOK p) → (elems L [0]).card = cnt0 L
  | [], _ => by simp [elems, cnt0]
  | (P, D) :: L, hL => by
    obtain ⟨-, hlt, hnd, -⟩ := hL (P, D) List.mem_cons_self
    have ih := card_elems0 L (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    rw [card_eq_sum_ones, sum_elems_cons P D L [0] hlt]
    simp only [sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hnd, ih, cnt0]
    ring

theorem sum_elems0 : ∀ L : Levels, (∀ p ∈ L, LevelOK p) → ∑ a ∈ elems L [0], a = sm0 L
  | [], _ => by simp [elems, sm0]
  | (P, D) :: L, hL => by
    obtain ⟨-, hlt, hnd, -⟩ := hL (P, D) List.mem_cons_self
    have hc := card_elems0 L (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    have ih := sum_elems0 L (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    rw [sum_elems_cons P D L [0] hlt]
    simp only [sum_add_distrib, sum_const, smul_eq_mul, List.toFinset_card_of_nodup hnd]
    rw [← mul_sum, ← mul_sum, ih, List.sum_toFinset (fun d => d) hnd, List.map_id', sm0, hc]
    ring

/-! ## Kernel-evaluable sum over a block -/

def sumL : Levels → List ℕ → (ℕ → ℕ) → ℕ
  | [], T, g => (T.map g).sum
  | (P, D) :: L, T, g => sumL L T (fun r => (D.map fun d => g (d + P * r)).sum)

theorem sumL_eq : ∀ (L : Levels) (T : List ℕ) (g : ℕ → ℕ), (∀ p ∈ L, LevelOK p) → T.Nodup →
    ∑ e ∈ elems L T, g e = sumL L T g
  | [], T, g, _, hT => by
    simp only [elems, sumL]
    exact List.sum_toFinset g hT
  | (P, D) :: L, T, g, hL, hT => by
    obtain ⟨-, hlt, hnd, -⟩ := hL (P, D) List.mem_cons_self
    rw [sum_elems_cons P D L T hlt, sumL]
    rw [← sumL_eq L T _ (fun p hp => hL p (List.mem_cons_of_mem _ hp)) hT]
    refine sum_congr rfl fun r _ => ?_
    exact List.sum_toFinset _ hnd

/-! ## Jensen (tangent line) bound -/

theorem tangent {y S n : ℝ} (hy : 0 < y) (hS : 0 < S) :
    2 * n / S - y * n ^ 2 / S ^ 2 ≤ y⁻¹ := by
  have h0 : 0 ≤ (S - y * n) ^ 2 / (y * S ^ 2) := by positivity
  have h1 : y⁻¹ - (2 * n / S - y * n ^ 2 / S ^ 2) = (S - y * n) ^ 2 / (y * S ^ 2) := by
    field_simp
    ring
  linarith

theorem jensen (A : Finset ℕ) (y : ℕ → ℝ) (hy : ∀ a ∈ A, 0 < y a) :
    (A.card : ℝ) ^ 2 / ∑ a ∈ A, y a ≤ ∑ a ∈ A, (y a)⁻¹ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have hS : 0 < ∑ a ∈ A, y a := sum_pos hy hne
  calc (A.card : ℝ) ^ 2 / ∑ a ∈ A, y a
      = ∑ a ∈ A, (2 * (A.card : ℝ) / ∑ b ∈ A, y b - y a * (A.card : ℝ) ^ 2 / (∑ b ∈ A, y b) ^ 2) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_div, ← sum_mul]
        field_simp
        ring
    _ ≤ ∑ a ∈ A, (y a)⁻¹ := sum_le_sum fun a ha => tangent (hy a ha) hS

/-! ## Blocks -/

/-- `Q = 10^45`: the scale of the floored integer arithmetic. -/
def Q : ℕ := 10 ^ 45

structure Block where
  X : ℕ
  L : Levels
  T : List ℕ
  /-- number of low levels aggregated by Jensen's inequality -/
  k : ℕ

def place (b : Block) : Finset ℕ := (elems b.L b.T).image (fun e => b.X + 1 + e)

/-- The certified (floored) lower bound for `Q * ∑ x ∈ place b, 1/x`. -/
def blockLB (b : Block) : ℕ :=
  sumL (b.L.drop b.k) b.T (fun h =>
    Q * cnt0 (b.L.take b.k) * cnt0 (b.L.take b.k) /
      (cnt0 (b.L.take b.k) * (b.X + 1 + prodP (b.L.take b.k) * h) + sm0 (b.L.take b.k)))

theorem floor_le (q c S : ℕ) :
    ((q * c * c / S : ℕ) : ℝ) / q ≤ (c : ℝ) ^ 2 / S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, div_zero]; positivity
  have h := Nat.div_mul_le_self (q * c * c) S
  have h' : ((q * c * c / S : ℕ) : ℝ) * S ≤ (q : ℝ) * c ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h
    push_cast at this
    nlinarith [this]
  rw [div_le_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hS)]
  nlinarith [h']

theorem place_bound (b : Block) (hL : ∀ p ∈ b.L, LevelOK p) (hT : b.T.Nodup) :
    (blockLB b : ℝ) / Q ≤ ∑ x ∈ place b, (x : ℝ)⁻¹ := by
  set L1 := b.L.take b.k
  set L2 := b.L.drop b.k
  have hL1 : ∀ p ∈ L1, LevelOK p := fun p hp => hL p (List.mem_of_mem_take hp)
  have hL2 : ∀ p ∈ L2, LevelOK p := fun p hp => hL p (List.mem_of_mem_drop hp)
  have hlt1 : ∀ p ∈ L1, ∀ d ∈ p.2, d < p.1 := fun p hp => (hL1 p hp).2.1
  rw [place, sum_image (fun x _ y _ e => by simpa using e)]
  have hsplit : elems b.L b.T = elems (L1 ++ L2) b.T := by rw [List.take_append_drop]
  rw [hsplit, sum_elems_append L1 L2 b.T hlt1, blockLB, ← sumL_eq L2 b.T _ hL2 hT,
    Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun h _ => ?_
  have hc := card_elems0 L1 hL1
  have hs := sum_elems0 L1 hL1
  set c := cnt0 L1
  set C := prodP L1
  set S := c * (b.X + 1 + C * h) + sm0 L1 with hSdef
  have hy : ∀ a ∈ elems L1 [0], (0 : ℝ) < ((b.X + 1 + (a + C * h) : ℕ) : ℝ) := by
    intro a _; positivity
  have hJ := jensen (elems L1 [0]) (fun a => ((b.X + 1 + (a + C * h) : ℕ) : ℝ)) hy
  have hsum : ∑ a ∈ elems L1 [0], ((b.X + 1 + (a + C * h) : ℕ) : ℝ) = (S : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    have : ∀ a ∈ elems L1 [0], b.X + 1 + (a + C * h) = (b.X + 1 + C * h) + a := by
      intro a _; ring
    rw [sum_congr rfl this, sum_add_distrib, hs, sum_const, smul_eq_mul, hc, hSdef]
  rw [hsum, hc] at hJ
  exact le_trans (floor_le Q c S) hJ

/-! ## Gluing -/

def build : List Block → Finset ℕ
  | [] => ∅
  | b :: bs => build bs ∪ place b

def hi : List Block → ℕ
  | [] => 0
  | b :: _ => b.X + 1 + top b.L b.T

def totLB : List Block → ℕ
  | [] => 0
  | b :: bs => blockLB b + totLB bs

/-- Checks for one block, given that its levels are checked elsewhere. -/
def okB (alph : List (ℕ × List ℕ)) : List Block → Bool
  | [] => true
  | b :: bs => b.L.all (fun p => decide (p ∈ alph)) && decide b.T.Nodup && intB b.T &&
      (hi bs == 0 || (decide (2 * hi bs ≤ b.X + 1) && decide (top b.L b.T + 1 + hi bs ≤ b.X + 1))) &&
      okB alph bs

theorem place_range (b : Block) : ∀ x ∈ place b, b.X + 1 ≤ x ∧ x ≤ b.X + 1 + top b.L b.T := by
  intro x hx
  simp only [place, mem_image] at hx
  obtain ⟨e, he, rfl⟩ := hx
  have := elems_le b.L b.T e he
  omega

theorem place_free (b : Block) (hL : ∀ p ∈ b.L, LevelOK p) (hT : intB b.T = true) :
    Free (place b) := by
  have hE := elems_free b.L b.T hL hT
  intro x hx y hy z hz e
  simp only [place, mem_image] at hx hy hz
  obtain ⟨e1, h1, rfl⟩ := hx
  obtain ⟨e2, h2, rfl⟩ := hy
  obtain ⟨e3, h3, rfl⟩ := hz
  have := hE e1 h1 e2 h2 e3 h3 (by omega)
  omega

section
variable {alph : List (ℕ × List ℕ)} (halph : ∀ p ∈ alph, LevelOK p)
include halph

theorem okB_cons {b : Block} {bs : List Block} (h : okB alph (b :: bs) = true) :
    (∀ p ∈ b.L, LevelOK p) ∧ b.T.Nodup ∧ intB b.T = true ∧
    (hi bs = 0 ∨ (2 * hi bs ≤ b.X + 1 ∧ top b.L b.T + 1 + hi bs ≤ b.X + 1)) ∧
    okB alph bs = true := by
  simp only [okB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨fun p hp => halph p (h1 p hp), h2, h3, h4, h5⟩

theorem build_range : ∀ bs : List Block, okB alph bs = true →
    ∀ x ∈ build bs, 1 ≤ x ∧ x ≤ hi bs
  | [], _, _, hx => by simp [build] at hx
  | b :: bs, h, x, hx => by
    obtain ⟨-, -, -, hg, hrest⟩ := okB_cons halph h
    have ih := build_range bs hrest
    simp only [build, mem_union] at hx
    simp only [hi]
    rcases hx with hx | hx
    · have := ih x hx; omega
    · have := place_range b x hx; omega

theorem build_free : ∀ bs : List Block, okB alph bs = true → Free (build bs)
  | [], _ => by intro x hx; simp [build] at hx
  | b :: bs, h => by
    obtain ⟨hL, -, hT, hg, hrest⟩ := okB_cons halph h
    have hA := build_free bs hrest
    have rA := build_range halph bs hrest
    have hB := place_free b hL hT
    have rB := place_range b
    have mem : ∀ v ∈ build (b :: bs), (v ∈ build bs ∧ 1 ≤ v ∧ v ≤ hi bs) ∨
        (v ∈ place b ∧ b.X + 1 ≤ v ∧ v ≤ b.X + 1 + top b.L b.T) := by
      intro v hv
      simp only [build, mem_union] at hv
      rcases hv with hv | hv
      · exact Or.inl ⟨hv, rA v hv⟩
      · exact Or.inr ⟨hv, rB v hv⟩
    intro x hx y hy z hz e
    rcases mem x hx with ⟨hx, hx1, hx2⟩ | ⟨hx, hx1, hx2⟩ <;>
    rcases mem y hy with ⟨hy, hy1, hy2⟩ | ⟨hy, hy1, hy2⟩ <;>
    rcases mem z hz with ⟨hz, hz1, hz2⟩ | ⟨hz, hz1, hz2⟩ <;>
    first
      | exact hA x hx y hy z hz e
      | exact hB x hx y hy z hz e
      | omega

theorem build_sum : ∀ bs : List Block, okB alph bs = true →
    (totLB bs : ℝ) / Q ≤ ∑ x ∈ build bs, (x : ℝ)⁻¹
  | [], _ => by simp [totLB, build]
  | b :: bs, h => by
    obtain ⟨hL, hTn, -, hg, hrest⟩ := okB_cons halph h
    have ih := build_sum bs hrest
    have rA := build_range halph bs hrest
    have rB := place_range b
    have hdisj : Disjoint (build bs) (place b) := by
      rw [disjoint_left]
      intro v hv hv'
      have := rA v hv
      have := rB v hv'
      omega
    rw [build, sum_union hdisj, totLB, Nat.cast_add, add_div]
    linarith [ih, place_bound b hL hTn]

end

end K3
