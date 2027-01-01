module

public import EditRadius.Occurrence

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem reverse_budget {X T : Word} {n : ℕ} (h : Path n X T) : Path n T X := by
  sorry

theorem Track.backwards {X T P F R : Word} {n : ℕ} (t : Track X T n) (h : X = P++F++R) :
    Path (t.u (P.length+F.length)-t.u P.length)
      (sl T (t.f P.length) (t.f (P.length+F.length))) F := by
  sorry

theorem Track.chain {X T : Word} {n i j k : ℕ} (t : Track X T n)
    (ij : i ≤ j) (jk : j ≤ k) (hw : k ≤ X.length) :
    sl T (t.f i) (t.f j) ++ sl T (t.f j) (t.f k) = sl T (t.f i) (t.f k) ∧
    (t.u j-t.u i) + (t.u k-t.u j) = t.u k-t.u i := by
  sorry

end EditRadius
