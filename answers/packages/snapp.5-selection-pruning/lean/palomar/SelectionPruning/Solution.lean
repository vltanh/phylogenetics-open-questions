module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SelectionPruning

/-- A binomial sample likelihood at frequency x. -/
noncomputable def bernstein (n j : ℕ) (x : ℝ) : ℝ :=
  (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)

/-- The conditional refinement interval after retaining nonnegative likelihood mass. -/
noncomputable def conditioned (numerator denominator missingNumerator missingTotal : ℝ) : ℝ :=
  (numerator + missingNumerator) / (denominator + missingTotal)

end SelectionPruning

open scoped BigOperators
open SelectionPruning

namespace SelectionPruningChallenge

/-- The split contraction used by the original SNAPP and capped Bernstein pruning. -/
theorem bernstein_product (n m i j : ℕ) (hi : i ≤ n) (hj : j ≤ m) (x : ℝ) :
    bernstein n i x * bernstein m j x =
      ((n.choose i : ℝ) * (m.choose j : ℝ) / ((n + m).choose (i + j) : ℝ)) *
        bernstein (n + m) (i + j) x := by
  have hchoose : (((n + m).choose (i + j) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i + j ≤ n + m)).ne'
  have hexp : n + m - (i + j) = (n - i) + (m - j) := by omega
  simp only [SelectionPruning.bernstein, hexp, pow_add]
  field_simp [hchoose]

/-- With exact likelihoods summing to one, unrepresented total mass bounds each error. -/
theorem retained_mass_error {Pattern : Type*} [Fintype Pattern] (truth retained : Pattern → ℝ)
    (hret : ∀ y, 0 ≤ retained y ∧ retained y ≤ truth y)
    (hnorm : ∑ y, truth y = 1) (y : Pattern) :
    retained y ≤ truth y ∧ truth y ≤ retained y + (1 - ∑ z, retained z) := by
  have hsum : truth y - retained y ≤ ∑ z, (truth z - retained z) :=
    Finset.single_le_sum (fun z _ => sub_nonneg.mpr (hret z).2) (Finset.mem_univ y)
  rw [Finset.sum_sub_distrib, hnorm] at hsum
  exact ⟨(hret y).2, by linarith⟩

/-- Conditioning on a retained ascertainment event with unknown dropped mass. -/
theorem ascertainment_interval (numerator denominator missingNumerator missingTotal cap : ℝ)
    (hn : 0 ≤ numerator) (hnd : numerator ≤ denominator) (hd : 0 < denominator)
    (hmiss : 0 ≤ missingNumerator) (horder : missingNumerator ≤ missingTotal)
    (hcap : missingTotal ≤ cap) :
    numerator / (denominator + cap) ≤
      conditioned numerator denominator missingNumerator missingTotal ∧
    conditioned numerator denominator missingNumerator missingTotal ≤
      (numerator + cap) / (denominator + cap) := by
  have htotal : 0 ≤ missingTotal := hmiss.trans horder
  have hdenMissing : 0 < denominator + missingTotal := by positivity
  have hdenCap : 0 < denominator + cap := by
    exact hdenMissing.trans_le (by linarith)
  unfold conditioned
  constructor
  · apply (div_le_div_iff₀ hdenCap hdenMissing).2
    calc
      numerator * (denominator + missingTotal) ≤ numerator * (denominator + cap) :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      _ ≤ (numerator + missingNumerator) * (denominator + cap) :=
        mul_le_mul_of_nonneg_right (by linarith) hdenCap.le
  · calc
      _ ≤ (numerator + missingTotal) / (denominator + missingTotal) :=
        div_le_div_of_nonneg_right (by linarith) hdenMissing.le
      _ ≤ _ := (div_le_div_iff₀ hdenMissing hdenCap).2 (by
        have h := mul_nonneg (sub_nonneg.mpr hnd) (sub_nonneg.mpr hcap)
        nlinarith)

end SelectionPruningChallenge
