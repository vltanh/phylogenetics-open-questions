module

public import EntryRepair.PaddingDefs
public import EntryRepair.Equivalence

@[expose] public section

namespace EntryRepair

variable {R : Type}

theorem single_gap (M : Matrix R Nat Bool) (start stop : R → Nat)
    (nonempty : ∀ r, start r < stop r)
    (gapless : ∀ r c, (M r c).isSome = true ↔ start r ≤ c ∧ c < stop r)
    (r : R) (c : Nat) (t : Fin 3) :
    3 * start r < 3 * start r + 1 ∧ 3 * start r + 1 < 3 * stop r - 1 ∧
    ((pad M start r (c,t)).isSome = true ↔
      3 * start r ≤ 3*c+t.val ∧ 3*c+t.val < 3 * stop r ∧
      3*c+t.val ≠ 3 * start r + 1) := by
  have h := nonempty r
  refine ⟨by omega, by omega, ?_⟩
  simp only [pad]
  split
  · rw [gapless]
    omega
  · split
    · simp
      omega
    · rw [Option.isSome_map, gapless]
      omega

private def extend (mask : R → Nat → Bool) (r : R) (p : Nat × Fin 3) : Bool :=
  if p.2 = 2 then mask r p.1 else false

private theorem extend_cost (M : Matrix R Nat Bool) (start : R → Nat)
    (cells : List (R × Nat)) (mask : R → Nat → Bool) :
    cost (blocks cells) (fun _ _ => 1) (pad M start) (erase (pad M start) (extend mask)) =
      cost cells (fun _ _ => 1) M (erase M mask) := by
  induction cells with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨r,c⟩
    change cost ((r,c,0) :: (r,c,1) :: (r,c,2) :: blocks t) _ _ _ = _
    simp only [cost, ih]
    simp [pad, erase, extend]

private theorem restrict_cost (M : Matrix R Nat Bool) (start : R → Nat)
    (cells : List (R × Nat)) (d : R → Nat × Fin 3 → Bool) :
    cost cells (fun _ _ => 1) M (erase M (fun r c => d r (c,2))) ≤
      cost (blocks cells) (fun _ _ => 1) (pad M start) (erase (pad M start) d) := by
  induction cells with
  | nil => exact Nat.le_refl _
  | cons p t ih =>
    rcases p with ⟨r,c⟩
    change _ ≤ cost ((r,c,0) :: (r,c,1) :: (r,c,2) :: blocks t) _ _ _
    simp only [cost]
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (by simp [pad, erase]) ih

theorem pad_budget (M : Matrix R Nat Bool) (start : R → Nat)
    (cells : List (R × Nat)) (k : Nat) :
    RemovalBudget (blocks cells) (fun _ _ => 1) (pad M start) Bool k ↔
      RemovalBudget cells (fun _ _ => 1) M Bool k := by
  constructor
  · rintro ⟨d, s, h, fit, bound⟩
    refine ⟨fun r c => d r (c,2), s, fun b c => h b (c,2), ?_,
      Nat.le_trans (restrict_cost M start cells d) bound⟩
    intro r c a ha
    exact fit r (c,2) a (by simpa [pad,erase] using ha)
  · rintro ⟨d,s,h,fit,bound⟩
    refine ⟨extend d, s, fun b p => if p.2 = 2 then h b p.1 else false,
      ?_, by rw [extend_cost]; exact bound⟩
    rintro r ⟨c,t⟩ a ha
    by_cases ht : t = 2
    · simpa [ht] using fit r c a (by simpa [pad, erase, extend, ht] using ha)
    · simp [pad, erase, extend, ht] at ha ⊢
      exact ha.2.2

end EntryRepair
