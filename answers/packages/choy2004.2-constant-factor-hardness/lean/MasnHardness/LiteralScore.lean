module

public import MasnHardness.CoreTracks
public import MasnHardness.LiteralBound

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

namespace LiteralCase
open Arm

variable {q : ℕ} {W : Switch q} {i j k : Slot q} {r s : Layer q}
  {x y z : Arm q} {A B H : Finset (Slot q)} {S : Finset (Arm q)}
  {K : Finset (Option (Slot q))}

lemma make_literal (g : Free W A) :
    Literal (frameNet univ) (tower W) (number (frameNet A) id Function.injective_id) (chosen A) := by
  obtain ⟨D,p⟩ := get_normal (frameNet univ) (chosen A)
  obtain ⟨R,m⟩ := get_normal (tower W) (chosen A)
  exact ⟨number_reduced (hg:=Function.injective_id) (plain A).isReduced,
    by simp [full_frame,tower_labels], by simp [number_labels,framed_labels],
    ⟨_,p,(restricted_frame p).numbered⟩,⟨_,m,(restricted_tower g m).numbered⟩⟩

lemma independent_set (W : Switch q) :
    ∃ A, Free W A ∧ A.card = optimum W := by
  have n : (univ.powerset.filter (Free W)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Free]⟩⟩
  obtain ⟨A,g,m⟩ := Finset.exists_mem_eq_sup _ n card
  exact ⟨A,(mem_filter.mp g).2,m.symm⟩

lemma literal_lower (W : Switch q) :
    optimum W + 1 ≤ StrictOpt (frameNet univ) (tower W) := by
  obtain ⟨A,g,m⟩ := independent_set W
  rw [← m,← chosen_size]
  unfold StrictOpt
  refine le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr ?_,_,?_,_,make_literal g⟩)
  · simp [full_frame,tower_labels]
  · simp [number_labels,framed_labels]

end LiteralCase

/-- `thm:literal` Unsubdivided agreement on the switch construction has score one plus its independence number. -/
theorem Proof.literal_score {q : ℕ} (W : LiteralCase.Switch q)
    (c : ∀ i, ¬ LiteralCase.Linked W i i) :
    let N := LiteralCase.frameNet (univ : Finset (Slot q))
    let M := LiteralCase.tower W
    IsReduced N ∧ IsReduced M ∧ Labels N = univ ∧ Labels M = univ ∧
      N.vertices.card ≤ 6*(q+1)+1 ∧
      M.vertices.card = 26*(q+1)^2+17*(q+1)+1 ∧
      StrictOpt N M = LiteralCase.optimum W + 1 := by
  exact ⟨(LiteralCase.plain _).isReduced,(LiteralCase.towerPlan W).isReduced,
    LiteralCase.full_frame,LiteralCase.tower_labels W,LiteralCase.frame_size _,
    LiteralCase.tower_size W,le_antisymm (LiteralCase.literal_upper W c) (LiteralCase.literal_lower W)⟩


end
end MasnHardnessChallenge
