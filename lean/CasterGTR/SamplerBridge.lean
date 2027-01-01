module

public import CasterGTR.Global
public import CasterGTR.ColumnDistribution

/-! # Identification of the binary resolution experiment with a species tree -/

@[expose] public noncomputable section

namespace CasterGTRStatement.Comparison

open TreeModel Finset MeasureTheory
variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {π : α → ℝ} {Q : Matrix α α ℝ}

/-- The compact locus law is the observable marginal of the full coalescent
on a binary tree with the indicated split. -/
theorem caterpillar_law (b : Bool) (o : Leaves) {v : Leaves → ℝ} {r τ T : ℝ}
    (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hrev : ∀ i j, π i * Q i j = π j * Q j i) :
    let σ := speciesCat hτ hT n
    let e := taxon b o
    σ.IsBinary ∧
    (∀ i j, i ≠ j → ({i,j} ∈ unroot σ.clusters ↔ mate (e i) (if b then 0 else 1) = e j)) ∧
    IsRateLaw (Measure.dirac ()) (catField v r b o) ∧
    (geneLaw σ (Measure.dirac ()) (catField v r b o) π Q).map (fun p => p.2 ∘ e.symm) =
      locus π Q b o v r τ T n := by
  intro σ e
  have hs : σ.IsBinary := by
    simp only [σ, TreeModel.SpeciesTree.IsBinary, speciesCat]
    decide +kernel
  have he : ∀ (c : Bool) (z i j : Leaves), i ≠ j →
      ({i,j} ∈ unroot ({{0},{1},{2},{3},{0,1},{0,1,2},univ} : Finset (Finset Leaves)) ↔
        mate (taxon c z i) (if c then 0 else 1) = taxon c z j) := by decide
  have hl : IsRateLaw (Measure.dirac ()) (catField v r b o) := by
    refine ⟨inferInstance, fun _ => measurable_const, ?_,
      fun _ _ a d => continuous_const.intervalIntegrable a d⟩
    intro ω D t
    unfold catField
    split_ifs <;> first | exact hr | apply hv
  refine ⟨hs,he b o,hl,?_⟩
  rw [geneLaw_eq]
  exact CasterGTR.History.Coupling.column_law b o hv hr hτ hT n hπ hn (Q := Q) ⟨hq,hz⟩ hrev

end CasterGTRStatement.Comparison
