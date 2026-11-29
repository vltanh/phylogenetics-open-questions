module

public import RootBlob.QuartetAverage
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace RootBlob

open scoped BigOperators

/-- `m` sampled lineages from each of two source populations. -/
abbrev Sample (m : ℕ) := Fin m ⊕ Fin m

/-- The empirical distribution on the first population's lineages. -/
def firstPopulation (m : ℕ) : Sample m → ℝ
  | Sum.inl _ => 1 / m
  | Sum.inr _ => 0

/-- The empirical distribution on the second population's lineages. -/
def secondPopulation (m : ℕ) : Sample m → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1 / m

theorem firstPopulation_probability {m : ℕ} (hm : 0 < m) :
    IsProbability (firstPopulation m) := by
  constructor
  · intro a
    cases a <;> simp [firstPopulation, le_of_lt hm]
  · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
    simp [firstPopulation, Fintype.sum_sum_type, hm0]

theorem secondPopulation_probability {m : ℕ} (hm : 0 < m) :
    IsProbability (secondPopulation m) := by
  constructor
  · intro a
    cases a <;> simp [secondPopulation, le_of_lt hm]
  · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
    simp [secondPopulation, Fintype.sum_sum_type, hm0]

private theorem sum_ite_same {m : ℕ} (j : Fin m) (A B : ℝ) :
    (∑ i : Fin m, if i = j then A else B) = A + ((m : ℝ) - 1) * B := by
  have h : ∀ i : Fin m, (if i = j then A else B) =
      B + (if i = j then A - B else 0) := by
    intro i
    by_cases hij : i = j <;> simp [hij]
  simp_rw [h, Finset.sum_add_distrib]
  simp
  ring

/-- Exact collision correction for sampling two lineages from each empirical population. -/
theorem finite_sampling_identity {m : ℕ} (hm : 0 < m)
    (K : Sample m → Sample m → Sample m → Sample m → ℝ) (q : ℝ)
    (hq : ∀ i j k l : Fin m,
      K (Sum.inl i) (Sum.inl j) (Sum.inr k) (Sum.inr l) =
        if i = j ∨ k = l then 1 else q) :
    quartetForm K (firstPopulation m) (firstPopulation m)
      (secondPopulation m) (secondPopulation m) =
        (2 / m - 1 / (m : ℝ) ^ 2) + (1 - 1 / m) ^ 2 * q := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hcount : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      if i = j ∨ k = l then (1 : ℝ) else q) =
      2 * (m : ℝ) ^ 3 - (m : ℝ) ^ 2 + (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * q := by
    have hin : ∀ i j : Fin m, (∑ k : Fin m, ∑ l : Fin m,
        if i = j ∨ k = l then (1 : ℝ) else q) =
        if i = j then (m : ℝ)^2 else (m : ℝ) * (1 + ((m : ℝ) - 1) * q) := by
      intro i j
      by_cases hij : i = j
      · simp [hij, pow_two]
      · simp only [hij, false_or]
        have hl : ∀ k : Fin m, (∑ l : Fin m, if k = l then (1 : ℝ) else q) =
            1 + ((m : ℝ) - 1) * q := by
          intro k
          simpa only [eq_comm] using sum_ite_same k 1 q
        simp_rw [hl]
        simp
    simp_rw [hin]
    have hj : ∀ i : Fin m,
        (∑ j : Fin m, if i = j then (m : ℝ)^2 else
          (m : ℝ) * (1 + ((m : ℝ) - 1) * q)) =
        (m : ℝ)^2 + ((m : ℝ)-1) * ((m : ℝ) * (1 + ((m : ℝ)-1)*q)) := by
      intro i
      simpa only [eq_comm] using sum_ite_same i ((m : ℝ)^2)
        ((m : ℝ) * (1 + ((m : ℝ)-1)*q))
    simp_rw [hj]
    simp
    ring
  unfold quartetForm
  simp only [Fintype.sum_sum_type, firstPopulation, secondPopulation,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  simp_rw [hq]
  calc
    _ = (1 / (m : ℝ)) ^ 4 *
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          if i = j ∨ k = l then (1 : ℝ) else q) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      rw [hcount]
      field_simp [hm0]
      <;> ring

/-- A family of quartet laws consistent under retaining two distinct samples from each source. -/
def PairConsistent (K : (m : ℕ) → Sample m → Sample m → Sample m → Sample m → ℝ)
    (q : ℝ) : Prop :=
  ∀ m, 2 ≤ m → ∀ i j k l : Fin m, i ≠ j → k ≠ l →
    K m (Sum.inl i) (Sum.inl j) (Sum.inr k) (Sum.inr l) = q

/-- Copies of a leaf make the matching pair a resolved cherry. -/
def CloneLaw {α : Type*} (K : α → α → α → α → ℝ) : Prop :=
  ∀ a c d, a ≠ c → a ≠ d → K a a c d = 1

/-- Projective consistency and the clone convention give the exact finite-sample correction. -/
theorem projective_finite_bound
    (K : (m : ℕ) → Sample m → Sample m → Sample m → Sample m → ℝ)
    (q : ℝ) (hlaws : ∀ m, 2 ≤ m → QuartetLaws (K m)) (hpsd : ∀ m, 2 ≤ m → KernelPSD (K m))
    (hclone : ∀ m, 2 ≤ m → CloneLaw (K m)) (hconsistent : PairConsistent K q)
    {m : ℕ} (hm : 2 ≤ m) :
    1 / 3 ≤ (2 / m - 1 / (m : ℝ) ^ 2) + (1 - 1 / m) ^ 2 * q := by
  have hmpos : 0 < m := lt_of_lt_of_le (by decide) hm
  have hid := finite_sampling_identity hmpos (K m) q (by
    intro i j k l
    by_cases hij : i = j
    · subst j
      simp only [true_or, ite_true]
      exact hclone m hm _ _ _ (by simp) (by simp)
    · by_cases hkl : k = l
      · subst l
        simp only [or_true, ite_true]
        rw [(hlaws m hm).pair_swap]
        exact hclone m hm _ _ _ (by simp) (by simp)
      · simp only [hij, hkl, false_or, ite_false]
        exact hconsistent m hm i j k l hij hkl)
  rw [← hid]
  exact paired_sampling_bound (K m) (hlaws m hm) (hpsd m hm) _ _
    (firstPopulation_probability hmpos) (secondPopulation_probability hmpos)

/-- No projectively consistent two-population genealogy law is anomalous. -/
theorem extendible_pair_bound
    (K : (m : ℕ) → Sample m → Sample m → Sample m → Sample m → ℝ)
    (q : ℝ) (hq : 0 ≤ q)
    (hlaws : ∀ m, 2 ≤ m → QuartetLaws (K m)) (hpsd : ∀ m, 2 ≤ m → KernelPSD (K m))
    (hclone : ∀ m, 2 ≤ m → CloneLaw (K m)) (hconsistent : PairConsistent K q) :
    1 / 3 ≤ q := by
  by_contra! hsmall
  let ε : ℝ := 1 / 3 - q
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (2 / ε))
  have hm2 : 2 < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hmnat : 2 ≤ m := by exact_mod_cast le_of_lt hm2
  have hmpos : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hnum : 2 / ε < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have heps : 2 / (m : ℝ) < ε := by
    apply (div_lt_iff₀ hmpos).2
    have := (div_lt_iff₀ hε).1 hnum
    nlinarith
  have hfinite := projective_finite_bound K q hlaws hpsd hclone hconsistent hmnat
  have hinv : 0 < (1 : ℝ) / m := one_div_pos.2 hmpos
  have hinv1 : (1 : ℝ) / m ≤ 1 := by
    exact (div_le_iff₀ hmpos).2 (by linarith)
  have hcoef : (1 - (1 : ℝ) / m) ^ 2 ≤ 1 := by nlinarith
  have hprod : (1 - (1 : ℝ) / m)^2 * q ≤ q := by
    simpa using mul_le_mul_of_nonneg_right hcoef hq
  have hsq : 0 ≤ (1 : ℝ) / (m : ℝ)^2 := by positivity
  dsimp [ε] at heps
  linarith

/-- Pair coalescence before entering the shared ancestral structure strengthens the bound. -/
theorem stem_coalescence_bound (q s : ℝ) (hq : 1 / 3 ≤ q) (hs : 0 ≤ s) :
    1 - 2 * s / 3 ≤ (1 - s) + s * q := by nlinarith

/-- In particular, any valid probability of surviving the pair stems preserves the bound. -/
theorem stem_matching_bound (q s : ℝ) (hq : 1 / 3 ≤ q)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 / 3 ≤ (1 - s) + s * q := by
  have h := stem_coalescence_bound q s hq hs0
  linarith

/-- A positive chance of a pre-boundary pair coalescence makes the bound strict. -/
theorem stem_matching_strict (q s : ℝ) (hq : 1 / 3 ≤ q)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 / 3 < (1 - s) + s * q := by
  have h := stem_coalescence_bound q s hq hs0
  linarith

end RootBlob
