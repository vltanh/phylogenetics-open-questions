module

public import EditRadius.Carve

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem keep_flanks (L R U V : Word) :
    lev (L ++ U ++ R) (L ++ V ++ R) ≤ lev U V := by
  have p := (lev_iff U V _).mp le_rfl
  apply (lev_iff ..).mpr
  simpa only [Nat.zero_add, Nat.add_zero] using
    ((Path.refl L 0).append p).append (Path.refl R 0)

theorem charge {X T L A R U : Word} {n : ℕ} {t : Track X T n} (h : Carve t L A R U) :
    ∃ c, lev (L ++ copies U c ++ R) T + lev A (copies U c) ≤ n := by
  obtain ⟨x, y, a, v, b, order, bound, pref, suff, box, row⟩ := h
  have cut := t.replacing order bound (Or.inr rfl) (Or.inr rfl)
  have replaced : X.take x ++ sl T (t.f x) (t.f y) ++ X.drop y =
      L ++ copies U (a+v+b) ++ R := by
    rw [pref, row, suff, ← copies_append, ← copies_append]
    simp only [List.append_assoc]
  rw [replaced, row] at cut
  have cost := keep_flanks (copies U a) (copies U b) (sl X x y) (copies U v)
  rw [← box, copies_append, copies_append] at cost
  exact ⟨a+v+b, (Nat.add_le_add_left cost _).trans cut⟩

end EditRadius
