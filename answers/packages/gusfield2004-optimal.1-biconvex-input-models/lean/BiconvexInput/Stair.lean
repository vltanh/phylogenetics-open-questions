module

public import BiconvexInput.StairDefs
public import BiconvexInput.EndpointOrder

@[expose] public section
namespace BiconvexInput

private lemma mid_order {m : ℕ} {l r : Fin m → ℕ} {x y : Fin m}
    (e : midRank l r x ≤ midRank l r y) : l x + r x ≤ l y + r y := by
  unfold midRank at e
  by_contra! h
  have := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at this
  omega

theorem consistent_graph {m n : ℕ} (l r : Fin m → ℕ) (bound : ∀ x, r x < n)
    (ok : consistent l r) : Biconvex (intervals n l r) := by
  refine ⟨midRank l r,Fin.val,?_,Fin.val_injective,?_,?_⟩
  · intro x y h
    have eq := le_antisymm (mid_order h.le) (mid_order h.ge)
    unfold midRank at h
    rw [eq] at h
    exact Fin.ext (by omega)
  · intro i x y z a b hx hz
    exact ⟨hx.1.trans a,b.trans hz.2⟩
  · apply (columns_iff _ _ _ bound).mpr
    apply shape_columns
    intro x y z a b
    have h := mid_order a
    have g := mid_order b
    have f : l z < l y → r z ≤ r y := ok z y
    have k : l x < l y → r x ≤ r y := ok x y
    omega

theorem stair_order (k : ℕ) : Monotone (stairL k) ∧ Monotone (stairR k) := by
  constructor
  · intro x y e
    unfold stairL
    split_ifs <;> omega
  · intro x y e
    exact max_le_max e le_rfl

theorem stair_biconvex (k : ℕ) : Biconvex (stair k) := by
  apply consistent_graph
  · intro x
    dsimp [stairR]
    omega
  · intro x y lt
    have xy : x.val ≤ y.val :=
      by by_contra! t; exact lt.not_ge ((stair_order k).1 t.le)
    exact (stair_order k).2 xy

theorem stair_diagonal (k : ℕ) (x : Fin (24*k)) : stair k x x := by
  simp only [stair,intervals,stairL,stairR]
  split_ifs <;> omega

theorem switch_rows {k : ℕ} (i : Fin k) :
    let a := 8*k+4*i.val
    let c := 16*k+4*i.val
    stairL k a = 4*i.val ∧ stairL k (a+2) = 4*i.val+1 ∧
    stairL k c = a+1 ∧ stairL k (c+1) = a+3 ∧
    shiftL k i.val a = 4*i.val+1 ∧ shiftR k i.val a = a+1 ∧
    shiftL k i.val (a+2) = 4*i.val ∧ shiftR k i.val (a+2) = a+1 ∧
    shiftL k i.val c = a+2 ∧ shiftR k i.val c = c+1 ∧
    shiftL k i.val (c+1) = a+2 ∧ shiftR k i.val (c+1) = c := by
  dsimp only
  have a : stairL k (8*k+4*i.val) = 4*i.val := by
    unfold stairL
    split_ifs <;> omega
  have b : stairL k (8*k+4*i.val+2) = 4*i.val+1 := by
    unfold stairL
    split_ifs <;> omega
  have c : stairL k (16*k+4*i.val) = 8*k+4*i.val+1 := by
    unfold stairL
    split_ifs <;> omega
  have d : stairL k (16*k+4*i.val+1) = 8*k+4*i.val+3 := by
    unfold stairL
    split_ifs <;> omega
  simp [shiftL,shiftR,stairR,a,b,c,d]
  split_ifs <;> omega

end BiconvexInput
