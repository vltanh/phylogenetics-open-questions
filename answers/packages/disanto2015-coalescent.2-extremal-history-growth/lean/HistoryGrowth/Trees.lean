import HistoryGrowth.Defs

namespace HistoryGrowth

theorem leaves_eq_nodes_add_one (t : Tree) : leaves t = nodes t + 1 := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr => simp only [leaves, nodes, ihl, ihr]; omega

theorem leaves_pos (t : Tree) : 0 < leaves t := by
  rw [leaves_eq_nodes_add_one]
  omega

theorem card_node (t : Tree) : Fintype.card (Node t) = nodes t := by
  induction t with
  | leaf => exact Fintype.card_pempty
  | fork l r ihl ihr =>
      change Fintype.card (Option (Node l ⊕ Node r)) = _
      simp only [Fintype.card_option, Fintype.card_sum, ihl, ihr, nodes]

theorem above_refl (t : Tree) (u : Node t) : Above t u u := by
  induction t with
  | leaf => exact PEmpty.elim u
  | fork l r ihl ihr =>
      rcases u with _ | (u | u)
      · trivial
      · exact ihl u
      · exact ihr u

theorem historyCount_pos (t : Tree) : 0 < historyCount t := by
  have h : IsHistory t id := ⟨above_refl t, fun _ _ huv => huv⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨id, h⟩⟩

theorem history_upper (t : Tree) : historyCount t ≤ (nodes t) ^ (nodes t) := by
  classical
  calc
    historyCount t ≤ Fintype.card (Node t → Node t) := Fintype.card_subtype_le _
    _ = (nodes t) ^ (nodes t) := by simp [card_node]

theorem stem_leaves (t : Tree) (k : ℕ) : leaves (stem t k) = leaves t + k := by
  induction k with
  | zero => simp [stem]
  | succ k ih => simp [stem, leaves, ih, Nat.add_assoc]

theorem stem_nodes (t : Tree) (k : ℕ) : nodes (stem t k) = nodes t + k := by
  induction k with
  | zero => simp [stem]
  | succ k ih => simp [stem, nodes, ih, Nat.add_assoc]

theorem split_core (t : Tree) (k : ℕ) (u : Node t) :
    splitNode t k (coreNode t k u) = .inr u := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [coreNode, splitNode, ih]

theorem split_above (t : Tree) (k : ℕ) (u v : Node (stem t k)) :
    Above (stem t k) u v ↔ SplitAbove t (splitNode t k u) (splitNode t k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases u with _ | (u | u)
      · rcases v with _ | (v | v)
        · change True ↔ _
          simp [splitNode, SplitAbove]
        · change True ↔ _
          simp only [splitNode]
          cases hs : splitNode t k v <;> simp [SplitAbove]
        · exact PEmpty.elim v
      · rcases v with _ | (v | v)
        · change False ↔ _
          simp only [splitNode]
          cases hs : splitNode t k u <;> simp [SplitAbove]
        · rw [show Above (stem t (k + 1)) (some (.inl u)) (some (.inl v)) =
              Above (stem t k) u v from rfl, ih]
          simp only [splitNode]
          cases hu : splitNode t k u <;> cases hv : splitNode t k v <;>
            simp [SplitAbove]
        · exact PEmpty.elim v
      · exact PEmpty.elim u

theorem spine_injective (t : Tree) (root : Node t) (k : ℕ) :
    Function.Injective (spineNode t root k) := by
  induction k with
  | zero =>
      intro a b _
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      omega
  | succ k ih =>
      intro a b hab
      revert hab
      refine Fin.cases ?_ (fun a => ?_) a
      · refine Fin.cases ?_ (fun b => ?_) b
        · intro _; rfl
        · intro h
          change (none : Option (Node (stem t k) ⊕ PEmpty)) =
            some (.inl (spineNode t root k b)) at h
          cases h
      · refine Fin.cases ?_ (fun b => ?_) b
        · intro h
          change some (.inl (spineNode t root k a)) =
            (none : Option (Node (stem t k) ⊕ PEmpty)) at h
          cases h
        · intro hab
          change (some (.inl (spineNode t root k a)) : Option (Node (stem t k) ⊕ PEmpty)) =
            some (.inl (spineNode t root k b)) at hab
          exact congrArg Fin.succ (ih (Sum.inl.inj (Option.some.inj hab)))

theorem spine_above (t : Tree) (root : Node t) (hroot : Above t root root)
    (k : ℕ) (a b : Fin (k + 1)) :
    Above (stem t k) (spineNode t root k a) (spineNode t root k b) ↔ a.val ≤ b.val := by
  induction k with
  | zero =>
      change Above t root root ↔ a.val ≤ b.val
      have ha := a.isLt
      have hb := b.isLt
      exact iff_of_true hroot (by omega)
  | succ k ih =>
      refine Fin.cases ?_ (fun a => ?_) a
      · change True ↔ 0 ≤ b.val
        simp
      · refine Fin.cases ?_ (fun b => ?_) b
        · change False ↔ a.val + 1 ≤ 0
          simp
        · change Above (stem t k) (spineNode t root k a) (spineNode t root k b) ↔
            a.val + 1 ≤ b.val + 1
          exact (ih a b).trans Nat.add_le_add_iff_right.symm

theorem spine_above_core (t : Tree) (root : Node t)
    (hroot : ∀ u, Above t root u) (k : ℕ) (d : Fin (k + 1)) (u : Node t) :
    Above (stem t k) (spineNode t root k d) (coreNode t k u) := by
  induction k with
  | zero => exact hroot u
  | succ k ih =>
      refine Fin.cases ?_ (fun d => ?_) d
      · trivial
      · exact ih d

/-- A node that decodes to the core is literally the embedded core node. -/
theorem eq_core_of_split (t : Tree) (k : ℕ) (u : Node (stem t k)) (v : Node t)
    (h : splitNode t k u = .inr v) : u = coreNode t k v := by
  induction k generalizing v with
  | zero =>
      change (Sum.inr u : Fin 0 ⊕ Node t) = Sum.inr v at h
      exact Sum.inr.inj h
  | succ k ih =>
      rcases u with _ | (u | u)
      · simp [splitNode] at h
      · cases hs : splitNode t k u with
        | inl d => simp [splitNode, hs] at h
        | inr w =>
            have hw : w = v := by simpa [splitNode, hs] using h
            subst w
            change (some (Sum.inl u) : Option (Node (stem t k) ⊕ PEmpty)) =
              some (Sum.inl (coreNode t k v))
            rw [ih u v hs]
      · exact PEmpty.elim u

theorem spine_zero_above (t : Tree) (root : Node t)
    (hroot : ∀ u, Above t root u) (k : ℕ) (u : Node (stem t k)) :
    Above (stem t k) (spineNode t root k 0) u := by
  cases k with
  | zero => exact hroot u
  | succ k => trivial

end HistoryGrowth
