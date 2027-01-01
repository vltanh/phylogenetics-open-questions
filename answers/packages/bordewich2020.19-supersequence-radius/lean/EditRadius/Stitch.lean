module

public import EditRadius.Single

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem stitch {q n : ℕ} {U A : Fin q → Word} {c : Fin q → ℕ}
    {X T L G V R F Z : Word} {k : ℕ} (hk : k < q)
    (t : Track X T n) (h : X = L ++ G ++ V ++ R)
    (piece : SplitAt U A c {⟨k,hk⟩} V
      (sl T (t.f (L++G).length) (t.f ((L++G).length + V.length))) F
      (t.u ((L++G).length+V.length) - t.u (L++G).length))
    (tail : SplitAt U A c (initial q k) R (T.drop (t.f (L++G++V).length)) Z
      (n-t.u (L++G++V).length)) :
    SplitAt U A c (initial q (k+1)) (G++V++R) (T.drop (t.f L.length)) (G++F++Z)
      (n-t.u L.length) := by
  sorry

end EditRadius
