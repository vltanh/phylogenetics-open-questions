module

public import NNISPRGap.Model
public import NNISPRGap.Core

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Proposition 9** (`prop:moves`). Improving moves and trap comparisons from core and repair witnesses. -/
theorem local_edits {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    {n : ℕ} (G : Construction Ω E X R n) (q : Scale n) :
    edit G.D q (G.F (G.lift trap)) (G.F (G.lift mode)) ∧
    (∀ x ∈ G.boundary, edit G.D q (G.F x) (G.F (G.lift trap))) ∧
    ∀ x, x ≠ G.lift mode → ∃ y, share G.k x y ∧ edit G.D q (G.F x) (G.F y) := by
  obtain ⟨ht,hm,st,sm,_,_,hn⟩ := five_leaf_trap
  refine ⟨G.core trap mode ht hm (by omega) q,?_,?_⟩
  · intro x hx
    rcases G.neighbor x hx with ⟨T,hT,hN,rfl⟩|h
    · have := hn T hT hN
      exact G.core T trap hT ht (by omega) q
    · exact h q
  · intro x hx
    rcases G.repair x with ⟨T,hT,rfl⟩|⟨y,hy,he⟩
    · have hne : T ≠ mode := fun h => hx (congrArg G.lift h)
      rcases five_leaf_two_step_descent T hT hne with ⟨hS,hg⟩|⟨hb,hS,_,_,hg⟩
      · exact ⟨G.lift mode,G.leaf T mode hT hm hS,G.core T mode hT hm hg q⟩
      · exact ⟨G.lift bridge,G.leaf T bridge hT hb hS,G.core T bridge hT hb hg q⟩
    · exact ⟨y,hy,he q⟩


end NNISPRGap
