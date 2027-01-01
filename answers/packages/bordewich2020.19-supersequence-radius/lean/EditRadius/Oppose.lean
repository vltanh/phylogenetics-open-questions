module

public import EditRadius.BitWindow

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem opposite (r : ℕ) (X : Word) : ∃ v : Bits r, r < lev (binary r v) X := by
  classical
  let v : Bits r := fun j => if hasBit r (j.val*(4*r+1)) X then false else true
  refine ⟨v,?_⟩
  by_contra! ok
  obtain ⟨a⟩ := path_track ((lev_iff ..).mp ok)
  let b := fun i => i*(4*r+1)
  have total : b (r+1) = (binary r v).length := (blocks_length r (toBits v) (r+1)).symm
  have mono : Monotone b := fun i j h => Nat.mul_le_mul_right _ h
  obtain ⟨j,hj,quiet⟩ := a.quiet b _ (Nat.lt_succ_self _) (fun _ _ => mono (Nat.le_succ _)) total.le
  have he := (mono hj).trans total.le
  have bounds := mono (Nat.le_succ j)
  obtain ⟨same,slide⟩ := a.exact_span bounds he quiet
  have ended : b (j+1) = b j + (4*r+1) := Nat.succ_mul ..
  have eq := slide (b (j+1)) bounds le_rfl
  have endeq : a.f (b (j+1)) = a.f (b j) + (4*r+1) := by omega
  have cut : sl (binary r v) (b j) (b (j+1)) = panel r (v ⟨j,hj⟩) := by
    simpa only [b,binary,toBits,dite_eq_left hj] using blocks_slice r (toBits v) hj
  rw [cut,endeq] at same
  obtain ⟨left,right⟩ := a.band (bounds.trans he)
  have iff := hasBit_iff left right same.symm
  simp [v,b] at iff

end EditRadius
