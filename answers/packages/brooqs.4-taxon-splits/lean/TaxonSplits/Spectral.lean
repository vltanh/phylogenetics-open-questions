module

public import TaxonSplits.Isolation

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

open Matrix

/-- `thm:compress` Centered quadratic form control gives a uniform entrywise bound. -/
theorem proxy_error {n d : ℕ} (F : Distance n) (hs : ∀ i j, F i j = F j i)
    (hd : ∀ i, F i i = 0) (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (h : CenteredApprox F a ρ u L) (i j : Fin n) :
    |proxy a ρ u i j - F i j| ≤ L := by
  by_cases hij : i = j
  · subst j
    simpa [proxy, hd] using hL
  let v : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  have hc : Centered v := by
    simp [v, Centered, sum_sub_distrib, Pi.single_apply]
  have hv (w : Fin n → ℝ) : dot v w = w i - w j := by
    change v ⬝ᵥ w = _
    unfold v
    rw [sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]
  have hu : dot v v = 2 := by
    rw [hv]
    simp [v,hij,Ne.symm hij]
    norm_num
  have hf : dot v (mul F v) = -2 * F i j := by
    change dot v (F *ᵥ v) = _
    rw [hv]
    simp only [v,mulVec_sub,mulVec_single_one,Pi.sub_apply,Matrix.col_apply,hd,hs j i]
    ring
  have he := h v hc
  simp only [hf,hu,hv] at he
  rw [proxy,ite_eq_right hij]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

/-- `thm:compress` Spectral truncation spends its quadratic form error in the cutoff. -/
theorem spectral_support {n z d : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (hs : ∀ i j, obs i j = obs j i) (hd : ∀ i, obs i i = 0)
    (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (h : CenteredApprox obs a ρ u L)
    (r c : ℝ) (hr : 0 ≤ r) (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(productError tree w+(r+L)) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+(r+L))) :
    ∀ s t, IsIndex (D (proxy a ρ u)) s t → (c < t ↔ 0 < weight tree w s) := by
  refine product_support tree w hw ht _ (r+L) c (by positivity) ?_ hindex hc hwmin
  intro i j
  refine (abs_sub_le _ (obs i j) _).trans ?_
  rw [add_comm r L]
  exact add_le_add (proxy_error obs hs hd a ρ u L hL h i j) (hobs i j)

end TaxonSplitsProof
