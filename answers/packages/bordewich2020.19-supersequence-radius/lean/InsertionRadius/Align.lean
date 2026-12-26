module
public import InsertionRadius.Sample
@[expose] public noncomputable section
namespace InsertionRadius

variable {n k m : ℕ} {s t x y : Word}

theorem Path.refl (u : Word) (n : ℕ) : Path n u u := by
  induction u with
  | nil => exact .nil
  | cons _ _ ih => exact .pair (i:=0) (.inl rfl) ih

theorem Path.band (h : Path n s x) : s.length ≤ x.length+n ∧ x.length ≤ s.length+n := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem Path.more (h : Path n s x) (le : n ≤ m) : Path m s x := by
  induction h generalizing m with
  | nil => exact .nil
  | drop a _ ih => rw [show m = m-1+1 by omega]; exact .drop a (ih (by omega))
  | add b _ ih => rw [show m = m-1+1 by omega]; exact .add b (ih (by omega))
  | @pair _ i _ _ _ _ p _ ih =>
    rw [show m = m-i+i by omega]
    exact .pair p (ih (by omega))

theorem Path.append (h : Path n s x) (g : Path m t y) : Path (n+m) (s++t) (x++y) := by
  induction h with
  | nil => exact g.more (by omega)
  | drop a _ ih => exact (ih.drop a).more (by omega)
  | add b _ ih => exact (ih.add b).more (by omega)
  | pair p _ ih => exact (ih.pair p).more (by omega)

theorem chainPath {n m : ℕ} {s t x : Word} (h : Path n s t) (g : Path m t x) : Path (n+m) s x := by
  generalize e : s.length+t.length+x.length = z
  induction z using Nat.strong_induction_on generalizing n m s t x with
  | ind z ih =>
    cases h with
    | nil => exact g.more (by omega)
    | drop a h => exact ((ih _ (by simp_all only [List.length_cons]; omega) h g rfl).drop a).more (by omega)
    | add b h =>
      cases g with
      | drop _ g => exact (ih _ (by simp_all only [List.length_cons]; omega) h g rfl).more (by omega)
      | add c g => exact ((ih _ (by simp_all only [List.length_cons]; omega) (h.add b) g rfl).add c).more (by omega)
      | @pair _ _ _ _ _ c _ g => exact ((ih _ (by simp_all only [List.length_cons]; omega) h g rfl).add c).more (by omega)
    | @pair k i u v a b p h =>
      cases g with
      | drop _ g => exact ((ih _ (by simp_all only [List.length_cons]; omega) h g rfl).drop a).more (by omega)
      | add c g => exact ((ih _ (by simp_all only [List.length_cons]; omega) (h.pair p) g rfl).add c).more (by omega)
      | @pair _ j _ _ _ c q g =>
        have ok : a = c ∨ 1 ≤ i+j := by grind
        exact ((ih _ (by simp_all only [List.length_cons]; omega) h g rfl).pair ok).more (by omega)

theorem Replay.cost (h : Replay n s t x) : Path n t x := by
  induction h with
  | nil => exact .nil
  | drop _ b _ ih => exact ih.drop b
  | add c _ ih => exact ih.add c
  | pair p q _ ih => exact ih.pair (p.imp_left q)

end InsertionRadius
