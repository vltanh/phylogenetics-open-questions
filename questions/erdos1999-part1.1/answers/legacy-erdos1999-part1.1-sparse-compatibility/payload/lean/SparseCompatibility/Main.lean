import SparseCompatibility.FiniteProbability

namespace SparseCompatibility

open scoped BigOperators

variable {A I : Type*} [Fintype A] [Fintype I]

theorem block_card (l : ℕ) (b : Fin 3) : (block l b).card = l := by
  classical
  unfold block
  rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h)]
  simp

theorem missing_block_mass (p : A → ℝ) (hp : ∑ a, p a = 1)
    (l : ℕ) (b : Fin 3) (a : A) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ∀ j, z (b, j) ≠ a) =
      (1 - p a) ^ l := by
  classical
  calc
    _ = mass (iidWeight p) (fun z : Fin 3 × Fin l → A =>
        ∀ i ∈ block l b, z i ≠ a) := by
      apply mass_congr
      intro z
      simp [block]
    _ = (1 - p a) ^ (block l b).card := unequal_cylinder_mass p hp _ a
    _ = (1 - p a) ^ l := by rw [block_card]

theorem count_ge_three_of_hit_blocks (l : ℕ) (z : Fin 3 × Fin l → A) (a : A)
    (h : ∀ b : Fin 3, ∃ j : Fin l, z (b, j) = a) : 3 ≤ count z a := by
  classical
  choose f hf using h
  let g : Fin 3 → Fin 3 × Fin l := fun b => (b, f b)
  have hg : Function.Injective g := fun b c hbc => congrArg Prod.fst hbc
  have hsub : Finset.univ.image g ⊆ occurrences z a := by
    intro i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
    simp [occurrences, g, hf b]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg] at hc
  simpa [count] using hc

theorem separated_of_no_witness (l : ℕ) (good bad : Finset A)
    (z : Fin 3 × Fin l → A) (hm : ¬ missing l good z)
    (hr : ¬ repeated bad z) : separated z good bad := by
  classical
  constructor
  · intro a ha
    apply count_ge_three_of_hit_blocks l z a
    intro b
    by_contra h
    push_neg at h
    exact hm ⟨a, ha, b, h⟩
  · intro a ha
    by_contra h
    have hc : 3 ≤ (occurrences z a).card := by simpa [count] using h
    obtain ⟨S, hS, hcS⟩ := Finset.exists_subset_card_eq hc
    apply hr
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcS⟩, a, ha, ?_⟩
    intro i hi
    simpa [occurrences] using hS hi

theorem missing_mass_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good : Finset A) (x : ℝ)
    (hx1 : x ≤ 1) (hgood : ∀ a ∈ good, x ≤ p a) :
    mass (iidWeight p) (missing l good) ≤ 3 * good.card * (1 - x) ^ l := by
  classical
  let w := @iidWeight (Fin 3 × Fin l) A _ p
  have hw : ∀ z, 0 ≤ w z := iidWeight_nonneg p hp0
  calc
    mass w (missing l good) ≤ ∑ a ∈ good,
        mass w (fun z => ∃ b : Fin 3, ∀ j : Fin l, z (b, j) ≠ a) := by
      exact mass_exists_le_sum w hw good _
    _ ≤ ∑ a ∈ good, ∑ b : Fin 3,
        mass w (fun z => ∀ j : Fin l, z (b, j) ≠ a) := by
      apply Finset.sum_le_sum
      intro a _
      simpa using mass_exists_le_sum w hw (Finset.univ : Finset (Fin 3))
        (fun b z => ∀ j : Fin l, z (b, j) ≠ a)
    _ = ∑ a ∈ good, ∑ _b : Fin 3, (1 - p a) ^ l := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact missing_block_mass p hp1 l b a
    _ ≤ ∑ _a ∈ good, ∑ _b : Fin 3, (1 - x) ^ l := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro _ _
      exact pow_le_pow_left₀ (sub_nonneg.mpr (coordinate_le_one p hp0 hp1 a))
        (sub_le_sub_left (hgood a ha) 1) l
    _ = 3 * good.card * (1 - x) ^ l := by simp; ring

theorem repeated_mass_bound [DecidableEq I] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (bad : Finset A) (y : ℝ) (hy : 0 ≤ y) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (repeated (I := I) bad) ≤
      ((Fintype.card I).choose 3 : ℝ) * y ^ 2 := by
  classical
  let w := @iidWeight I A _ p
  have hw : ∀ z, 0 ≤ w z := iidWeight_nonneg p hp0
  calc
    mass w (repeated bad) ≤
        ∑ S ∈ (Finset.univ : Finset I).powersetCard 3,
          mass w (fun z => ∃ a ∈ bad, ∀ i ∈ S, z i = a) := by
      exact mass_exists_le_sum w hw _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset I).powersetCard 3,
          ∑ a ∈ bad, mass w (fun z => ∀ i ∈ S, z i = a) := by
      apply Finset.sum_le_sum
      intro S _
      exact mass_exists_le_sum w hw bad _
    _ = ∑ _S ∈ (Finset.univ : Finset I).powersetCard 3,
          ∑ a ∈ bad, (p a) ^ 3 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
      apply Finset.sum_congr rfl
      intro a _
      rw [equal_cylinder_mass p hp1 S a, hcard]
    _ ≤ ∑ _S ∈ (Finset.univ : Finset I).powersetCard 3, y ^ 2 := by
      exact Finset.sum_le_sum (fun _ _ => cubic_mass_bound p hp0 hp1 bad y hy hbad)
    _ = ((Fintype.card I).choose 3 : ℝ) * y ^ 2 := by simp

/-- The paper's finite-sample theorem. No concentration hypothesis is assumed:
the law is explicitly the iid product law on all 3*l sample coordinates. -/
theorem finite_sample_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * (1 - x) ^ l + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  classical
  let w := @iidWeight (Fin 3 × Fin l) A _ p
  have hw : ∀ z, 0 ≤ w z := iidWeight_nonneg p hp0
  calc
    mass w (fun z => ¬ separated z good bad) ≤
        mass w (fun z => missing l good z ∨ repeated bad z) := by
      apply mass_mono w hw
      intro z hz
      by_contra hn
      push_neg at hn
      exact hz (separated_of_no_witness l good bad z hn.1 hn.2)
    _ ≤ mass w (missing l good) + mass w (repeated bad) := mass_or_le w hw _ _
    _ ≤ 3 * good.card * (1 - x) ^ l + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
      apply add_le_add
      · exact missing_mass_bound p hp0 hp1 l good x hx1 hgood
      · simpa using repeated_mass_bound (I := Fin 3 × Fin l) p hp0 hp1 bad y hy hbad

theorem finite_sample_bound_exp (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * Real.exp (-x * l) + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  apply (finite_sample_bound p hp0 hp1 l good bad x y hx1 hy hgood hbad).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbase : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hx1) hbase l
  simpa only [Real.exp_mul_natCast] using hpow

/-- Explicit all-n bound underlying the n log n rate. The hypotheses are the
actual categorical masses; the CFN specialization uses cited Steel bounds. -/
theorem sparse_sample_bound (p : A → ℝ) (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (n l : ℕ) (hn : 0 < n)
    (good bad : Finset A) (hcard : good.card ≤ n) (a b : ℝ)
    (ha0 : 0 ≤ a) (han : a ≤ n) (hb : 0 ≤ b)
    (hgood : ∀ s ∈ good, a / n ≤ p s)
    (hbad : ∀ s ∈ bad, p s ≤ b / (n : ℝ) ^ 2)
    (hl : 3 * n * Real.log n ≤ (l : ℝ) * a) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 / (n : ℝ) ^ 2 + ((3 * l).choose 3 : ℝ) * (b / (n : ℝ) ^ 2) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : a / n ≤ 1 := (div_le_one hnR).mpr han
  have hy : 0 ≤ b / (n : ℝ) ^ 2 := div_nonneg hb (sq_nonneg _)
  apply (finite_sample_bound_exp p hp0 hp1 l good bad (a / n)
    (b / (n : ℝ) ^ 2) hx hy hgood hbad).trans
  apply add_le_add_right
  have hlength : 3 * Real.log n ≤ (a / n) * l := by
    calc
      3 * Real.log n = (3 * n * Real.log n) / n := by field_simp [hnR.ne']; ring
      _ ≤ ((l : ℝ) * a) / n := div_le_div_of_nonneg_right hl hnR.le
      _ = (a / n) * l := by ring
  have he : Real.exp (-(a / n) * l) ≤ Real.exp (-(3 * Real.log n)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have heq : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg]
    have hinner : Real.exp (3 * Real.log n) = (n : ℝ) ^ 3 := by
      calc
        _ = (Real.exp (Real.log n)) ^ 3 := by
          simpa using Real.exp_natCast_mul 3 (Real.log n)
        _ = (n : ℝ) ^ 3 := by rw [Real.exp_log hnR]
    rw [hinner, inv_eq_one_div]
  calc
    3 * good.card * Real.exp (-(a / n) * l) ≤
        3 * n * Real.exp (-(3 * Real.log n)) := by
      have hcR : (good.card : ℝ) ≤ n := by exact_mod_cast hcard
      exact mul_le_mul (by nlinarith) he (Real.exp_pos _).le (by positivity)
    _ = 3 / (n : ℝ) ^ 2 := by rw [heq]; field_simp [hnR.ne']; ring

end SparseCompatibility
