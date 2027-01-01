module

public import EditRadius.Backward

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem carve_split {q n : ℕ} {U A : Fin q → Word} {i : Fin q}
    {X T P R : Word} {t : Track X T n} (h : X = P ++ A i ++ R)
    (cut : Carve t P (A i) R (U i)) :
    ∃ d : ℕ, ∀ c : Fin q → ℕ, c i = d →
      SplitAt U A c {i} (A i) (sl T (t.f P.length) (t.f (P.length + (A i).length)))
        (copies (U i) d) (t.u (P.length+(A i).length)-t.u P.length) := by
  obtain ⟨x, y, a, v, b, xy, yX, pre, post, factor, row⟩ := cut
  have first : P.length + (copies (U i) a).length = x := by
    simpa only [List.length_append, List.length_take_of_le (xy.trans yX)] using
      (congrArg List.length pre).symm
  have total : X.length = P.length + (A i).length + R.length := by
    simpa only [List.length_append] using congrArg List.length h
  have last : y + (copies (U i) b).length = P.length + (A i).length := by
    have len := congrArg List.length post
    rw [List.length_drop, List.length_append] at len
    omega
  have left := t.backwards (P := P) (F := copies (U i) a) (R := X.drop x)
    (by rw [← pre, List.take_append_drop])
  have right := t.backwards (P := X.take y) (F := copies (U i) b) (R := R)
    (by rw [List.append_assoc, ← post, List.take_append_drop])
  rw [first] at left
  rw [List.length_take_of_le yX, last] at right
  have px : P.length ≤ x := by omega
  have ye : y ≤ P.length + (A i).length := by omega
  obtain ⟨joinLeft, costLeft⟩ := t.chain px xy yX
  obtain ⟨joinRight, costRight⟩ := t.chain (px.trans xy) ye (by omega)
  refine ⟨a+v+b, ?_⟩
  intro c hc
  have mid : SplitAt U A c {i} (sl X x y) (sl T (t.f x) (t.f y))
      (copies (U i) v) (t.u y - t.u x) := by
    have path := reverse_budget (t.between x y xy yX).2.2
    rw [row] at path ⊢
    exact .piece factor hc path
  have split := SplitAt.cat (disjoint_empty_right _)
    (SplitAt.cat (disjoint_empty_left _) (.fixed left) mid) (.fixed right)
  rwa [empty_union, union_empty, ← factor, joinLeft, joinRight, copies_append, copies_append,
    costLeft, costRight] at split

end EditRadius
