module

public import PhyloGrammar.Model

public section

open scoped BigOperators Matrix

namespace PhyloGrammar

variable {N R Γ : Type*} {d : ℕ}
  [finiteN : Fintype N] [DecidableEq N] [Fintype R] [DecidableEq Γ]

omit [Fintype N] in
theorem nullable_map_closed (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (q : N → ℝ)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (a : N) :
    qMap g z q a ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

omit [Fintype N] in
theorem nullable_map_mono (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (p q : N → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hpq : p ≤ q) : qMap g z p ≤ qMap g z q := by
  sorry

include finiteN in
theorem nullable_unique (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (hc : SilentContractive g) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃! q : N → ℝ, (∀ a, q a ∈ Set.Icc (0 : ℝ) 1) ∧ qMap g z q = q := by
  sorry

omit [Fintype N] in
theorem nullable_brackets (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (q : N → ℝ)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (fixed : qMap g z q = q) (k : ℕ) :
    (∀ a, ((qMap g z)^[k] (fun _ => 0)) a ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a, ((qMap g z)^[k] (fun _ => 1)) a ∈ Set.Icc (0 : ℝ) 1) ∧
    (qMap g z)^[k] (fun _ => 0) ≤ q ∧ q ≤ (qMap g z)^[k] (fun _ => 1) := by
  sorry

theorem same_span_closure (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (hc : SilentContractive g) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (q : N → ℝ) (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (inside shorter : N → ℝ)
    (recurrence : inside - (jac g z q).mulVec inside = shorter) :
    inside = ((1 : Matrix N N ℝ) - jac g z q)⁻¹ *ᵥ shorter := by
  sorry

theorem marked_count_derivative {H : Type*} (weight : H → ℝ) (count : H → ℕ)
    (nonnegative : ∀ h, 0 ≤ weight h) (masses : Summable weight)
    (first_moment : Summable (fun h => weight h * (count h : ℝ))) :
    HasDerivWithinAt (fun z : ℝ => ∑' h, weight h * z ^ count h)
      (∑' h, weight h * (count h : ℝ)) (Set.Icc (0 : ℝ) 1) 1 := by
  sorry

theorem em_jensen {H : Type*} (old new : H → ℝ)
    (ho : ∀ h, 0 ≤ old h) (hn : ∀ h, 0 ≤ new h)
    (hpos : ∀ h, 0 < old h → 0 < new h)
    (hso : Summable old) (hsn : Summable new) (_hm : 0 < ∑' h, old h)
    (hq : Summable (fun h => old h * Real.log (new h / old h)))
    (hj : 0 ≤ ∑' h, old h * Real.log (new h / old h)) :
    (∑' h, old h) ≤ ∑' h, new h := by
  sorry

end PhyloGrammar
