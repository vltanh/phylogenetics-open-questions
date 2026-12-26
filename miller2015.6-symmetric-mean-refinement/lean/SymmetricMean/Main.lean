import SymmetricMean.Converse

noncomputable section
namespace SymmetricMean
open Finset

/-- An invariant objective's unique minimizer is fixed in every clade coordinate. -/
theorem invariant_risk_fixed (bs : List ℕ) (F : CladeTree (Leaves bs) → ℝ)
    (m : CladeTree (Leaves bs)) (hm : UniqueMin F m)
    (hF : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ T, F (relabel g T) = F T) :
    FixedTree bs m := by
  intro g hg S
  have heq : relabel g m = m := unique_min_fixed F m hm (relabel g) (hF g hg)
  have hlen := congrArg (fun T : CladeTree (Leaves bs) => T.length (S.image g)) heq
  simpa only [relabel_image_length] using hlen.symm

/-- Main refinement theorem for an arbitrary invariant risk with unique minimizer. -/
theorem invariant_risk_refinement (bs : List ℕ) (F : CladeTree (Leaves bs) → ℝ)
    (m : CladeTree (Leaves bs)) (hm : UniqueMin F m)
    (hF : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ T, F (relabel g T) = F T) :
    ∀ S, 0 < m.length S → Cylinder bs S := by
  exact fixed_tree_refines bs m (invariant_risk_fixed bs F m hm hF)

/-- Explicit finite-data equivariance: the index permutation preserves weights,
    while relabeling is an isometry on the actual distance coordinates. -/
theorem finite_risk_invariant {α I : Type*} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I]
    (d : CladeTree α → CladeTree α → ℝ) (w : I → ℝ) (sample : I → CladeTree α)
    (g : Equiv.Perm α) (p : Equiv.Perm I)
    (hw : ∀ i, w (p i) = w i)
    (hs : ∀ i, sample (p i) = relabel g (sample i))
    (hd : ∀ A B, d (relabel g A) (relabel g B) = d A B)
    (T : CladeTree α) :
    (∑ i, w i * d (relabel g T) (sample i) ^ 2) =
      ∑ i, w i * d T (sample i) ^ 2 := by
  classical
  calc
    (∑ i, w i * d (relabel g T) (sample i) ^ 2) =
        ∑ i, w (p i) * d (relabel g T) (sample (p i)) ^ 2 :=
      (Equiv.sum_comp p _).symm
    _ = ∑ i, w i * d T (sample i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hw i, hs i, hd T (sample i)]

/-- Finite-data version: any nonnegative weighted sample with the specified
    relabeling symmetry has no extraneous positive mean clade. -/
theorem finite_mean_refinement (bs : List ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (w : I → ℝ) (sample : I → CladeTree (Leaves bs))
    (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∑ i, w i * d T (sample i) ^ 2) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∃ p : Equiv.Perm I, (∀ i, w (p i) = w i) ∧
        (∀ i, sample (p i) = relabel g (sample i)))
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    ∀ S, 0 < m.length S → Cylinder bs S := by
  apply invariant_risk_refinement bs _ m hm
  intro g hg T
  obtain ⟨p,hw,hs⟩ := hsym g hg
  exact finite_risk_invariant d w sample g p hw hs (hiso g hg) T

end SymmetricMean
