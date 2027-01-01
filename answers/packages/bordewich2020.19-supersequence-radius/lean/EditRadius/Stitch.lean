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
  have gap := SplitAt.fixed (U := U) (A := A) (c := c)
    (t.backwards (P := L) (F := G) (R := V++R) (by simpa only [List.append_assoc] using h))
  rw [← List.length_append] at gap piece
  have head := SplitAt.cat (disjoint_empty_left _) gap piece
  rw [empty_union] at head
  obtain ⟨tags, fresh⟩ := initial_step hk
  have full := SplitAt.cat fresh head tail
  have ij : L.length ≤ (L++G).length := by simp
  have jk : (L++G).length ≤ (L++G++V).length := by simp
  have hw : (L++G++V).length ≤ X.length := by simp [h]
  obtain ⟨join, cost⟩ := t.chain ij jk hw
  obtain ⟨before, spent, _⟩ := t.between _ _ (ij.trans jk) hw
  obtain ⟨bound, budget⟩ := t.lim _ hw
  have rest : sl T (t.f L.length) (t.f (L++G++V).length) ++
      T.drop (t.f (L++G++V).length) = T.drop (t.f L.length) := by
    simpa only [sl, List.take_length] using sl_join T before bound
  rw [← tags, join, rest, cost, Nat.add_comm _ (n - _),
    Nat.sub_add_sub_cancel budget spent] at full
  exact full

end EditRadius
