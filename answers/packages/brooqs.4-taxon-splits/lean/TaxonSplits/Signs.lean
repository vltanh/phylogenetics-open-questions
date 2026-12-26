module

public import TaxonSplits.Projection

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

open Matrix

lemma signed_alignment (s : Split n) (v : Fin n → ℝ) (c : ℝ)
    (h : ∀ i, |splitVector s i - c * v i| < |splitVector s i|) :
    (∀ i, 0 < v i ↔ i ∈ s.val) ∨ (∀ i, 0 < v i ↔ i ∈ opposite s) := by
  have h₁ (i) (hi : i ∈ s.val) : 0 < c * v i := by
    have hv := h i
    rw [sv_pos hi,abs_of_pos (split_stats s).1] at hv
    linarith [(abs_lt.mp hv).2]
  have h₂ (i) (hi : i ∉ s.val) : c * v i < 0 := by
    have hv := h i
    rw [sv_neg (mem_opp.mpr hi),abs_neg,abs_of_pos (split_stats s).2.1] at hv
    linarith [(abs_lt.mp hv).1]
  rcases le_total 0 c with hc|hc
  · left
    intro i
    constructor
    · intro hi
      exact Classical.byContradiction fun hn =>
        (h₂ i hn).not_ge (mul_nonneg hc hi.le)
    intro hi
    exact lt_of_not_ge fun hz => (h₁ i hi).not_ge (mul_nonpos_of_nonneg_of_nonpos hc hz)
  right
  intro i
  rw [mem_opp]
  constructor
  · intro hi hmem
    exact (h₁ i hmem).not_ge (mul_nonpos_of_nonpos_of_nonneg hc hi.le)
  intro hi
  exact lt_of_not_ge fun hz => (h₂ i hi).not_ge (mul_nonneg_of_nonpos_of_nonpos hc hz)

/-- `prop:spectral` Projecting the reference vector onto the observed line certifies its signs. -/
theorem projected_sign {n : ℕ} (s : Split n) (F : Distance n)
    (hF : ∀ i j, F i j = F j i) (θ R : ℝ) (hθ : 0 < θ) (hR : 0 ≤ R)
    (v : Fin n → ℝ) (hv : Leading F v)
    (herror : OperatorError F ((fun i j => base i j) + θ • coefficient s) R)
    (hgap : R < θ * splitEigenvalue s)
    (hmarg : ∀ i, R / (θ*splitEigenvalue s - R) < |splitVector s i|) :
    (∀ i, 0 < v i ↔ i ∈ s.val) ∨ (∀ i, 0 < v i ↔ i ∈ opposite s) := by
  have hp := projection_bound s hF hθ hR hv herror hgap
  let c := v ⬝ᵥ splitVector s
  let u := splitVector s - c • v
  have hnv : v ⬝ᵥ v = 1 := hv.2.1
  have hns : splitVector s ⬝ᵥ splitVector s = 1 := sv_unit s
  have he : u ⬝ᵥ u = 1 - (v ⬝ᵥ splitVector s)^2 := by
    simp only [u,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hnv,hns,c,dotProduct_comm (splitVector s) v]
    ring
  apply signed_alignment s v c
  intro i
  have hl : u i * u i ≤ u ⬝ᵥ u :=
    single_le_sum (f := fun j => u j * u j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  have hn := div_nonneg hR (sub_pos.mpr hgap).le
  apply lt_of_le_of_lt _ (hmarg i)
  change |u i| ≤ _
  rw [← sq_le_sq₀ (abs_nonneg _) hn,sq_abs,sq]
  exact hl.trans (he.le.trans hp)

/-- `prop:spectral` The Euclidean margin suffices for the same sign classification. -/
theorem spectral_sign {n : ℕ} (s : Split n) (F : Distance n)
    (hF : ∀ i j, F i j = F j i) (θ R : ℝ) (hθ : 0 < θ) (hR : 0 ≤ R)
    (v : Fin n → ℝ) (hv : Leading F v)
    (herror : OperatorError F ((fun i j => base i j) + θ • coefficient s) R)
    (hgap : R < θ * splitEigenvalue s)
    (hmarg : ∀ i, Real.sqrt 2 * R / (θ*splitEigenvalue s - R) < |splitVector s i|) :
    (∀ i, 0 < v i ↔ i ∈ s.val) ∨ (∀ i, 0 < v i ↔ i ∈ opposite s) := by
  apply projected_sign s F hF θ R hθ hR v hv herror hgap
  intro i
  have h : 1 ≤ Real.sqrt 2 := by
    exact Real.one_le_sqrt.mpr (by norm_num)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (le_mul_of_one_le_left hR h)
    (sub_pos.mpr hgap).le) (hmarg i)

end TaxonSplitsProof
