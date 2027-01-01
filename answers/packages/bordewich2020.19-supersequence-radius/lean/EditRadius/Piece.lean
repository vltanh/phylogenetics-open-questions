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
  sorry

end EditRadius
