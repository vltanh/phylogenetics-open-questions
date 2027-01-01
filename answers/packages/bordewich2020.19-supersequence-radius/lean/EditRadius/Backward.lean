module

public import EditRadius.Occurrence

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem reverse_budget {X T : Word} {n : ℕ} (h : Path n X T) : Path n T X := by
  induction h with
  | nil => exact .nil
  | drop a _ ih => exact ih.add a
  | add b _ ih => exact ih.drop b
  | pair ok _ ih => exact ih.pair (ok.imp_left Eq.symm)

theorem Track.backwards {X T P F R : Word} {n : ℕ} (t : Track X T n) (h : X = P++F++R) :
    Path (t.u (P.length+F.length)-t.u P.length)
      (sl T (t.f P.length) (t.f (P.length+F.length))) F := by
  have bound : P.length + F.length ≤ X.length := by simp [h]
  have path := (t.between P.length _ (Nat.le_add_right ..) bound).2.2
  rw [(slice_three h rfl rfl).2.1] at path
  exact reverse_budget path

theorem Track.chain {X T : Word} {n i j k : ℕ} (t : Track X T n)
    (ij : i ≤ j) (jk : j ≤ k) (hw : k ≤ X.length) :
    sl T (t.f i) (t.f j) ++ sl T (t.f j) (t.f k) = sl T (t.f i) (t.f k) ∧
    (t.u j-t.u i) + (t.u k-t.u j) = t.u k-t.u i := by
  obtain ⟨fij, uij, _⟩ := t.between i j ij (jk.trans hw)
  obtain ⟨fjk, ujk, _⟩ := t.between j k jk hw
  exact ⟨sl_join T fij fjk, by omega⟩

end EditRadius
