import CompleteCoverage.Trees

namespace CompleteCoverage

universe u v
open scoped BigOperators
variable {α : Type u} [DecidableEq α] [Fintype α]

def flipEquiv (x : α) : (α → Bool) ≃ (α → Bool) where
  toFun := flip x
  invFun := flip x
  left_inv := flip_twice x
  right_inv := flip_twice x

@[simp] theorem factor_not (b : Bool) : factor (!b) = -factor b := by
  cases b <;> norm_num [factor]

theorem sign_cases (b : α → Bool) : sign b = 1 ∨ sign b = -1 := by
  have aux : ∀ s : Finset α,
      (∏ x ∈ s, factor (b x)) = 1 ∨ (∏ x ∈ s, factor (b x)) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.prod_insert hx]
        rcases ih with ih | ih <;> rw [ih] <;> cases hb : b x <;> norm_num [factor, hb]
  exact aux Finset.univ

@[simp] theorem sign_sq (b : α → Bool) : sign b * sign b = 1 := by
  rcases sign_cases b with h | h <;> rw [h] <;> norm_num

theorem sign_flip (x : α) (b : α → Bool) : sign (flip x b) = -sign b := by
  have he : ∏ y ∈ Finset.univ.erase x, factor (flip x b y) =
      ∏ y ∈ Finset.univ.erase x, factor (b y) := by
    apply Finset.prod_congr rfl
    intro y hy
    simp only [Finset.mem_erase] at hy
    simp [hy.1]
  unfold sign
  rw [← Finset.mul_prod_erase Finset.univ (fun y => factor (flip x b y))
    (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ (fun y => factor (b y))
    (Finset.mem_univ x), he, flip_same, factor_not]
  ring

/-- Cancellation is applied to observations, not postulated for tree laws. -/
theorem signed_cancel (x : α) (f : (α → Bool) → ℝ)
    (hf : ∀ b, f (flip x b) = f b) : ∑ b, sign b * f b = 0 := by
  have he := (flipEquiv x).sum_comp (fun b => sign b * f b)
  change (∑ b, sign (flip x b) * f (flip x b)) = ∑ b, sign b * f b at he
  simp_rw [sign_flip, hf, neg_mul, Finset.sum_neg_distrib] at he
  linarith

theorem sign_sum_zero (x : α) : (∑ b : α → Bool, sign b) = 0 := by
  simpa using signed_cancel x (fun _ => 1) (by intro b; rfl)

theorem denominator_pos : 0 < denominator α := by
  exact pow_pos (by norm_num) _

theorem denominator_ne_zero : denominator α ≠ 0 := ne_of_gt denominator_pos

theorem mask_mass_nonneg (s : ℝ) (hs : s = 1 ∨ s = -1) (b : α → Bool) :
    0 ≤ maskMass s b := by
  apply div_nonneg _ (le_of_lt denominator_pos)
  rcases hs with rfl | rfl <;> rcases sign_cases b with h | h <;>
    rw [h] <;> norm_num

theorem mask_mass_sum (s : ℝ) (x : α) : (∑ b : α → Bool, maskMass s b) = 1 := by
  have hc : (Fintype.card (α → Bool) : ℝ) = denominator α := by
    simp [denominator, Fintype.card_fun]
  unfold maskMass
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sign_sum_zero x]
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [hc]
  exact div_self denominator_ne_zero

theorem mask_expectation_difference (s : ℝ) (f : (α → Bool) → ℝ) :
    maskExpectation s f - maskExpectation (-s) f =
      (2*s / denominator α) * ∑ b, sign b * f b := by
  unfold maskExpectation
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [maskMass]
  ring

theorem mask_expectation_bounds (s : ℝ) (hs : s = 1 ∨ s = -1) (x : α)
    (f : (α → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
    0 ≤ maskExpectation s f ∧ maskExpectation s f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun b _ => mul_nonneg (mask_mass_nonneg s hs b) (hf b).1)
  · calc
      maskExpectation s f ≤ ∑ b, maskMass s b * 1 :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hf b).2
          (mask_mass_nonneg s hs b))
      _ = 1 := by simpa using mask_mass_sum s x

theorem proper_restrictions_equal (c d : List α) (keep : α → Bool)
    (x : α) (hx : keep x = false) (s : ℝ) (f : Tree α → ℝ) :
    maskExpectation s (fun b => f (restrict keep (bicomb c d b))) =
      maskExpectation (-s) (fun b => f (restrict keep (bicomb c d b))) := by
  apply sub_eq_zero.mp
  rw [mask_expectation_difference, signed_cancel x]
  · ring
  · intro b
    rw [restrict_bicomb_flip c d b keep x hx]

theorem proper_joint_experiments_equal (c d : List α) (w : (α → Bool) → ℝ)
    (hw : ∀ keep, w keep ≠ 0 → ∃ x, keep x = false)
    (s : ℝ) (f : (α → Bool) → Tree α → ℝ) :
    observedExpectation c d w s f = observedExpectation c d w (-s) f := by
  apply Finset.sum_congr rfl
  intro keep _
  by_cases hk : w keep = 0
  · simp [hk]
  · obtain ⟨x, hx⟩ := hw keep hk
    rw [proper_restrictions_equal c d keep x hx s (f keep)]

theorem target_mask_rule (c d : List α) (b : α → Bool)
    (hcd : List.Disjoint c d) (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    ((∀ x ∈ c, b x = true) ∧ (∀ x ∈ d, b x = false)) ↔
      b = targetMask c.toFinset := by
  constructor
  · rintro ⟨hc, hd⟩
    funext x
    rcases hcover x with hx | hx
    · simp [targetMask, List.mem_toFinset.mpr hx, hc x hx]
    · have hn : x ∉ c := fun hc => hcd hc hx
      simp [targetMask, hn, hd x hx]
  · intro h
    subst b
    constructor
    · intro x hx; simp [targetMask, hx]
    · intro x hx
      have hn : x ∉ c := fun hc => hcd hc hx
      simp [targetMask, hn]

theorem clade_indicator_decomposition (c d : List α) (b : α → Bool)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    indicator (Clade c.toFinset (bicomb c d b)) =
      indicator (b = targetMask c.toFinset) + indicator (∀ x ∈ c, b x = false) := by
  simp only [indicator, bicomb_clade_rule c d b hc hd hcd, target_mask_rule c d b hcd hcover]
  have hcn : c.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hcn
  by_cases h : b = targetMask c.toFinset
  · subst b
    have hf : ¬∀ x ∈ c, targetMask c.toFinset x = false := by
      intro h
      have hh := h x (List.mem_toFinset.mp hx)
      simp [targetMask, hx] at hh
    simp [indicator, hf]
  · simp [indicator, h]

theorem signed_clade_sum (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    (∑ b : α → Bool, sign b * indicator (Clade c.toFinset (bicomb c d b))) =
      sign (targetMask c.toFinset) := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
  have hxc : x ∉ c := fun hc => hcd hc hx
  have hinv : ∀ b : α → Bool,
      indicator (∀ y ∈ c, flip x b y = false) = indicator (∀ y ∈ c, b y = false) := by
    intro b
    have he : (∀ y ∈ c, flip x b y = false) ↔ (∀ y ∈ c, b y = false) := by
      apply forall_congr'
      intro y
      apply forall_congr'
      intro hy
      have hyx : y ≠ x := by intro h; subst y; exact hxc hy
      rw [flip_other x y b hyx]
    simp [indicator, he]
  simp_rw [clade_indicator_decomposition c d _ hc hd hcd hcover, mul_add]
  have hz := signed_cancel x (fun b => indicator (∀ y ∈ c, b y = false)) hinv
  rw [Finset.sum_add_distrib, hz, add_zero]
  simp [indicator]

/-- Every prescribed nontrivial clade has an explicit nonzero ambiguity. -/
theorem clade_gap (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    cladeProbability c d (sign (targetMask c.toFinset)) -
      cladeProbability c d (-sign (targetMask c.toFinset)) = 2 / denominator α := by
  unfold cladeProbability
  rw [mask_expectation_difference, signed_clade_sum c d hc hd hcd hcover]
  have hs := sign_sq (targetMask c.toFinset)
  calc
    (2 * sign (targetMask c.toFinset) / denominator α) * sign (targetMask c.toFinset) =
        2 * (sign (targetMask c.toFinset) * sign (targetMask c.toFinset)) /
          denominator α := by ring
    _ = 2 / denominator α := by rw [hs]; ring

theorem clade_gap_pos (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    cladeProbability c d (-sign (targetMask c.toFinset)) <
      cladeProbability c d (sign (targetMask c.toFinset)) := by
  have h := clade_gap c d hc hd hcd hcover
  have hp : (0 : ℝ) < 2 / denominator α := div_pos (by norm_num) denominator_pos
  linarith

end CompleteCoverage
