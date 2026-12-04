import PhyloGrammar.Model

open scoped BigOperators Matrix
open Matrix

namespace PhyloGrammarDraft
open PhyloGrammar

variable {N R Σ : Type*} {d : ℕ}
  [Fintype N] [DecidableEq N] [Fintype R] [DecidableEq Σ]

theorem nullable_unique (g : Grammar N R (Obs d Σ)) (hg : Proper g)
    (hc : SilentContractive g) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃! q : N → ℝ, (∀ a, q a ∈ Set.Icc (0 : ℝ) 1) ∧ qMap g z q = q := by
  sorry

theorem nullable_is_fixed (g : Grammar N R (Obs d Σ)) (hg : Proper g)
    (hc : SilentContractive g) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    qMap g z (nullable g z) = nullable g z := by
  sorry

theorem nullable_brackets (g : Grammar N R (Obs d Σ)) (hg : Proper g)
    (hc : SilentContractive g) (k : ℕ) (a : N) :
    (qMap g 1)^[k] (fun _ => 0) a ≤ nullable g 1 a ∧
      nullable g 1 a ≤ (qMap g 1)^[k] (fun _ => 1) a := by
  sorry

theorem same_span_closure (g : Grammar N R (Obs d Σ)) (hg : Proper g)
    (hc : SilentContractive g) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (w : Obs d Σ) (hw : w ≠ empty) :
    (fun a => likelihood g a w z) =
      ((1 : Matrix N N ℝ) - jac g z (nullable g z))⁻¹ *ᵥ shorterSum g z w := by
  sorry

theorem marked_count_derivative (g : Grammar N R (Obs d Σ)) (hg : Proper g)
    (hc : SilentContractive g) (a : N) (w : Obs d Σ) :
    HasDerivWithinAt (likelihood g a w)
      (∑' t : Fibre g a w, weight g t.val * (count g t.val : ℝ))
      (Set.Icc (0 : ℝ) 1) 1 := by
  sorry

theorem em_jensen {H : Type*} (old new : H → ℝ)
    (ho : ∀ h, 0 ≤ old h) (hn : ∀ h, 0 ≤ new h)
    (hpos : ∀ h, 0 < old h → 0 < new h)
    (hso : Summable old) (hsn : Summable new) (hm : 0 < ∑' h, old h)
    (hq : Summable (fun h => old h * Real.log (new h / old h)))
    (hj : 0 ≤ ∑' h, old h * Real.log (new h / old h)) :
    (∑' h, old h) ≤ ∑' h, new h := by
  sorry

end PhyloGrammarDraft
