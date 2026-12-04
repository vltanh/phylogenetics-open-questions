import SymmetricMean.Main

noncomputable section
namespace SymmetricMean
open MeasureTheory

/-- Population-risk symmetry from literal measure preservation and isometry.
The construction of a BHV probability law is not assumed to be formalized here. -/
theorem law_risk_invariant {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (CladeTree α)]
    (d : CladeTree α → CladeTree α → ℝ) (μ : Measure (CladeTree α))
    (g : Equiv.Perm α) (hemb : MeasurableEmbedding (relabel g))
    (hpres : MeasurePreserving (relabel g) μ μ)
    (hiso : ∀ A B, d (relabel g A) (relabel g B) = d A B)
    (T : CladeTree α) :
    (∫ Y, d (relabel g T) Y ^ 2 ∂μ) = ∫ Y, d T Y ^ 2 ∂μ := by
  calc
    (∫ Y, d (relabel g T) Y ^ 2 ∂μ) =
        ∫ Y, d (relabel g T) (relabel g Y) ^ 2 ∂μ :=
      (hpres.integral_comp hemb _).symm
    _ = ∫ Y, d T Y ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun Y => congrArg (fun z : ℝ => z ^ 2) (hiso T Y))

/-- Population version with explicit geometric/probabilistic background hypotheses. -/
theorem population_mean_refinement (bs : List ℕ)
    [MeasurableSpace (CladeTree (Leaves bs))]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (μ : Measure (CladeTree (Leaves bs))) (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∫ Y, d T Y ^ 2 ∂μ) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      MeasurableEmbedding (relabel g) ∧ MeasurePreserving (relabel g) μ μ)
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    ∀ S, 0 < m.length S → Cylinder bs S := by
  apply invariant_risk_refinement bs _ m hm
  intro g hg T
  exact law_risk_invariant d μ g (hsym g hg).1 (hsym g hg).2 (hiso g hg) T

/-- Every forbidden clade has a concrete incompatible symmetry translate. -/
theorem forbidden_clade_witness (bs : List ℕ) (S : Finset (Leaves bs))
    (hne : S.Nonempty) (hbad : ¬ Cylinder bs S) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ ¬ Compatible S (S.image g) := by
  classical
  by_contra h
  push_neg at h
  exact hbad (orbit_clade_is_cylinder bs S hne h)

/-- Quantitative version: approximate coordinate symmetry bounds every
    extraneous edge. This applies to actual weighted clade trees. -/
theorem approximate_symmetry_bound (bs : List ℕ) (T : CladeTree (Leaves bs))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnear : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ S,
      |T.length (S.image g) - T.length S| ≤ δ) :
    ∀ S, ¬ Cylinder bs S → T.length S ≤ δ := by
  classical
  intro S hbad
  by_cases hpos : 0 < T.length S
  · have hne : S.Nonempty := by
      by_contra hn
      have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simpa [he,T.empty_zero] using hpos
    obtain ⟨g,hg,hcross⟩ := forbidden_clade_witness bs S hne hbad
    have hz : T.length (S.image g) = 0 := by
      have hn : ¬ 0 < T.length (S.image g) := fun hp => hcross (T.compatible _ _ hpos hp)
      exact le_antisymm (le_of_not_gt hn) (T.nonnegative _)
    have hh := hnear g hg S
    simpa [hz,abs_of_nonneg (T.nonnegative S)] using hh
  · exact (le_of_not_gt hpos).trans hδ

end SymmetricMean
