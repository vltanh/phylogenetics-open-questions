import BalancedHistory.Trees

namespace BalancedHistory

theorem depth_atDepth (t : Tree) (u : Node t) (d : ℕ) (hd : d ≤ depth t u) :
    depth t (atDepth t u d hd) = d := by
  induction t generalizing d with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      cases d with
      | zero => rfl
      | succ d =>
          rcases u with _ | (u | u)
          · simp [depth] at hd
          · simpa [atDepth, depth] using congrArg Nat.succ (ihl u d (by simpa [depth] using hd))
          · simpa [atDepth, depth] using congrArg Nat.succ (ihr u d (by simpa [depth] using hd))

theorem above_atDepth (t : Tree) (u : Node t) (d : ℕ) (hd : d ≤ depth t u) :
    Above t (atDepth t u d hd) u := by
  induction t generalizing d with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      cases d with
      | zero => trivial
      | succ d =>
          rcases u with _ | (u | u)
          · simp [depth] at hd
          · exact ihl u d (by simpa [depth] using hd)
          · exact ihr u d (by simpa [depth] using hd)

theorem depth_le_of_above (t : Tree) (u v : Node t) (huv : Above t u v) :
    depth t u ≤ depth t v := by
  induction t with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      rcases u with _ | (u | u)
      · exact Nat.zero_le _
      · rcases v with _ | (v | v)
        · exact False.elim huv
        · exact Nat.add_le_add_right (ihl u v huv) 1
        · exact False.elim huv
      · rcases v with _ | (v | v)
        · exact False.elim huv
        · exact False.elim huv
        · exact Nat.add_le_add_right (ihr u v huv) 1

theorem atDepth_self (t : Tree) (u : Node t) :
    atDepth t u (depth t u) le_rfl = u := by
  induction t with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      rcases u with _ | (u | u)
      · rfl
      · exact congrArg (fun x : Node l => (some (Sum.inl x) : Node (.fork l r))) (ihl u)
      · exact congrArg (fun x : Node r => (some (Sum.inr x) : Node (.fork l r))) (ihr u)

theorem atDepth_of_above (t : Tree) (u v : Node t) (huv : Above t u v)
    (d : ℕ) (hd : d ≤ depth t u) :
    atDepth t u d hd = atDepth t v d (hd.trans (depth_le_of_above t u v huv)) := by
  induction t generalizing d with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      cases d with
      | zero => rfl
      | succ d =>
          rcases u with _ | (u | u)
          · simp [depth] at hd
          · rcases v with _ | (v | v)
            · exact False.elim huv
            · exact congrArg (fun x : Node l => (some (Sum.inl x) : Node (.fork l r)))
                (ihl u v huv d (by simpa [depth] using hd))
            · exact False.elim huv
          · rcases v with _ | (v | v)
            · exact False.elim huv
            · exact False.elim huv
            · exact congrArg (fun x : Node r => (some (Sum.inr x) : Node (.fork l r)))
                (ihr u v huv d (by simpa [depth] using hd))

/-- Ancestor depth determines the actual edge, because both candidates lie
on the ancestor path of the same event. -/
theorem eq_of_above_of_depth_eq (t : Tree) (u a b : Node t)
    (ha : Above t a u) (hb : Above t b u) (hd : depth t a = depth t b) : a = b := by
  have hea := atDepth_of_above t a u ha (depth t a) le_rfl
  have heb := atDepth_of_above t b u hb (depth t b) le_rfl
  rw [atDepth_self] at hea heb
  rw [hea, heb]
  congr 1 <;> assumption

theorem atDepth_mono (t : Tree) (u : Node t) (d e : ℕ)
    (hd : d ≤ depth t u) (he : e ≤ depth t u) (hde : d ≤ e) :
    Above t (atDepth t u d hd) (atDepth t u e he) := by
  have hbound : d ≤ depth t (atDepth t u e he) := by simpa [depth_atDepth] using hde
  have ha := above_atDepth t (atDepth t u e he) d hbound
  have heq := atDepth_of_above t (atDepth t u e he) u (above_atDepth t u e he) d hbound
  simpa only [heq] using ha

/-- Bounded, ancestry-monotone depths give actual matching histories. -/
def historyOfDepth (t : Tree) (f : Node t → ℕ)
    (hbound : ∀ u, f u ≤ depth t u)
    (hmono : ∀ u v, Above t u v → f u ≤ f v) : History t := by
  refine ⟨fun u => atDepth t u (f u) (hbound u), ?_, ?_⟩
  · exact fun u => above_atDepth t u (f u) (hbound u)
  · intro u v huv
    change Above t (atDepth t u (f u) (hbound u)) (atDepth t v (f v) (hbound v))
    rw [atDepth_of_above t u v huv]
    exact atDepth_mono t v (f u) (f v) _ (hbound v) (hmono u v huv)

theorem depth_historyOfDepth (t : Tree) (f : Node t → ℕ)
    (hbound : ∀ u, f u ≤ depth t u)
    (hmono : ∀ u v, Above t u v → f u ≤ f v) (u : Node t) :
    depth t ((historyOfDepth t f hbound hmono).val u) = f u :=
  depth_atDepth t u (f u) (hbound u)

theorem perfect_leaves (h : ℕ) : leaves (perfect h) = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [perfect, leaves, ih, pow_succ]; omega

theorem perfect_nodes (h : ℕ) : nodes (perfect h) = 2 ^ h - 1 := by
  have he := leaves_eq_nodes_add_one (perfect h)
  rw [perfect_leaves] at he
  omega

theorem perfect_depth_lt (h : ℕ) (u : Node (perfect h)) : depth (perfect h) u < h := by
  induction h with
  | zero => exact PEmpty.elim u
  | succ h ih =>
      rcases u with _ | (u | u)
      · exact Nat.zero_lt_succ h
      · exact Nat.add_lt_add_right (ih u) 1
      · exact Nat.add_lt_add_right (ih u) 1

end BalancedHistory
