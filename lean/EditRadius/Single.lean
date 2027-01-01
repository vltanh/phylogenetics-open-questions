module

public import EditRadius.Piece
public import EditRadius.Index

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem one_piece {q n r : ℕ} {U A : Fin q → Word} {i : Fin q} {J : Finset Start}
    {W X T P R : Word} {s : Slot} (t : Track X T n) (h : X = P ++ s.value ++ R)
    (hu : U i = periodAt W r J i.val s) (ha : A i = valueAt J i.val s)
    (cut : freeAt J i.val s → Carve t P s.value R (motif W r s.address)) :
    ∃ d : ℕ, ∀ c : Fin q → ℕ, c i = d →
      SplitAt U A c {i} s.value (sl T (t.f P.length) (t.f (P.length + s.value.length)))
        (pureSlot W r J i.val s d) (t.u (P.length+s.value.length)-t.u P.length) := by
  by_cases f : freeAt J i.val s
  · have ax : A i = s.value := by simpa [valueAt, f] using ha
    have ux : U i = motif W r s.address := by simpa [periodAt, f] using hu
    have cv : Carve t P (A i) R (U i) := by rw [ax,ux]; exact cut f
    obtain ⟨d,hd⟩ := carve_split (by rw [ax]; exact h) cv
    refine ⟨d,fun c hc => ?_⟩
    simpa only [ax, pureSlot, ← hu, f, ite_true, List.append_nil] using hd c hc
  · have empty : A i = [] := by simpa [valueAt,f] using ha
    refine ⟨0,fun c hc => ?_⟩
    have a : SplitAt U A c {i} [] [] [] 0 :=
      .piece (h := 0) (j := 0) (v := 0) empty hc .nil
    have b := SplitAt.fixed (U := U) (A := A) (c := c) (t.backwards h)
    simpa [pureSlot, f, copies] using SplitAt.cat (disjoint_empty_right _) a b

end EditRadius
