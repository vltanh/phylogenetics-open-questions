import BalancedSTAR.Defs

namespace BalancedSTAR.RTree

variable {α : Type*} [DecidableEq α]

theorem leaves_nonempty (t : RTree α) : t.leaves.Nonempty := by
  induction t with
  | leaf a => simp [leaves]
  | fork l r hl hr => exact hl.mono Finset.subset_union_left

theorem optLeaves_join (l r : Option (RTree α)) :
    optLeaves (join l r) = optLeaves l ∪ optLeaves r := by
  cases l <;> cases r <;> simp [join, optLeaves, leaves]

theorem mem_prune (keep : α → Prop) [DecidablePred keep]
    (t : RTree α) (a : α) :
    a ∈ optLeaves (prune keep t) ↔ a ∈ t.leaves ∧ keep a := by
  induction t with
  | leaf x => by_cases h : keep x <;> simp [prune, h, optLeaves, leaves] <;> aesop
  | fork l r hl hr =>
      simp only [prune, optLeaves_join, Finset.mem_union, hl, hr, leaves]
      tauto

theorem prune_ne_none (keep : α → Prop) [DecidablePred keep] (t : RTree α) :
    prune keep t ≠ none ↔ ∃ x ∈ t.leaves, keep x := by
  have h : ∀ q : Option (RTree α), q ≠ none ↔ (optLeaves q).Nonempty := by
    intro q
    cases q with
    | none => simp [optLeaves]
    | some u => simp [optLeaves, leaves_nonempty]
  rw [h]
  simp only [Finset.Nonempty, mem_prune]

theorem disjoint_prune (keep : α → Prop) [DecidablePred keep]
    (l r : RTree α) (h : Disjoint l.leaves r.leaves) :
    Disjoint (optLeaves (prune keep l)) (optLeaves (prune keep r)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp h (mem_prune keep l x |>.mp hx).1
    (mem_prune keep r x |>.mp hy).1

theorem pairDepth_zero (t : RTree α) (a b : α)
    (h : ¬(a ∈ t.leaves ∧ b ∈ t.leaves)) : pairDepth t a b = 0 := by
  cases t with
  | leaf x => rfl
  | fork l r =>
      have hl : ¬(a ∈ l.leaves ∧ b ∈ l.leaves) := by
        intro k
        exact h ⟨Finset.mem_union_left _ k.1, Finset.mem_union_left _ k.2⟩
      have hr : ¬(a ∈ r.leaves ∧ b ∈ r.leaves) := by
        intro k
        exact h ⟨Finset.mem_union_right _ k.1, Finset.mem_union_right _ k.2⟩
      simp [pairDepth, hl, hr]

theorem optDepth_join (l r : Option (RTree α)) (a b : α)
    (h : Disjoint (optLeaves l) (optLeaves r)) :
    optDepth (join l r) a b = optDepth l a b + optDepth r a b +
      (if a ∈ optLeaves l ∧ b ∈ optLeaves l ∧ r ≠ none then 1 else 0) +
      (if a ∈ optLeaves r ∧ b ∈ optLeaves r ∧ l ≠ none then 1 else 0) := by
  cases l with
  | none => cases r <;> simp [join, optDepth, optLeaves]
  | some l =>
      cases r with
      | none => simp [join, optDepth, optLeaves]
      | some r =>
          by_cases hl : a ∈ l.leaves ∧ b ∈ l.leaves
          · have hr : ¬(a ∈ r.leaves ∧ b ∈ r.leaves) := by
              intro k
              exact Finset.disjoint_left.mp h hl.1 k.1
            simp [join, optDepth, optLeaves, pairDepth, hl, hr,
              pairDepth_zero r a b hr]
          · by_cases hr : a ∈ r.leaves ∧ b ∈ r.leaves
            · simp [join, optDepth, optLeaves, pairDepth, hl, hr,
                pairDepth_zero l a b hl]
            · simp [join, optDepth, optLeaves, pairDepth, hl, hr,
                pairDepth_zero l a b hl, pairDepth_zero r a b hr]

/-- The pruning/suppression bridge, including suppression of a unary root. -/
theorem pruning_depth (keep : α → Prop) [DecidablePred keep]
    (t : RTree α) (ht : t.WellFormed) (a b : α) :
    optDepth (prune keep t) a b = keptDepth keep t a b := by
  revert ht
  induction t with
  | leaf x =>
      intro ht
      by_cases h : keep x <;> simp [prune, h, optDepth, pairDepth, keptDepth]
  | fork l r hl hr =>
      intro ht
      rcases ht with ⟨hwl, hwr, hd⟩
      rw [prune, optDepth_join _ _ a b (disjoint_prune keep l r hd)]
      simp only [mem_prune, prune_ne_none, hl hwl, hr hwr, keptDepth, cutCount]

theorem wellFormed_prune (keep : α → Prop) [DecidablePred keep]
    (t : RTree α) (ht : t.WellFormed) :
    ∀ u, prune keep t = some u → u.WellFormed := by
  revert ht
  induction t with
  | leaf a =>
      intro ht u hu
      by_cases ha : keep a
      · simp only [prune, if_pos ha, Option.some.injEq] at hu
        subst u
        trivial
      · simp [prune, ha] at hu
  | fork l r hl hr =>
      intro ht
      rcases ht with ⟨hwl, hwr, hd⟩
      intro u hu
      have hd' := disjoint_prune keep l r hd
      cases el : prune keep l with
      | none =>
          simp [prune, el, join] at hu
          exact hr hwr u hu
      | some l' =>
          cases er : prune keep r with
          | none =>
              simp [prune, el, er, join] at hu
              subst u
              exact hl hwl l' el
          | some r' =>
              simp [prune, el, er, join] at hu
              subst u
              refine ⟨hl hwl l' el, hr hwr r' er, ?_⟩
              simpa [el, er, optLeaves] using hd'

theorem pair_card_two (t : RTree α) (a b : α) (hab : a ≠ b)
    (ha : a ∈ t.leaves) (hb : b ∈ t.leaves) : 2 ≤ t.leaves.card := by
  have hs : ({a, b} : Finset α) ⊆ t.leaves := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa [hab] using Finset.card_le_card hs

theorem pair_depth_bound (t : RTree α) (ht : t.WellFormed)
    (a b : α) (hab : a ≠ b) (ha : a ∈ t.leaves) (hb : b ∈ t.leaves) :
    pairDepth t a b + 2 ≤ t.leaves.card := by
  revert ht ha hb
  induction t with
  | leaf x =>
      intro ht ha hb
      simp [leaves] at ha hb
      exact (hab (ha.trans hb.symm)).elim
  | fork l r hl hr =>
      intro ht ha hb
      rcases ht with ⟨hwl, hwr, hd⟩
      have hc : (leaves (.fork l r)).card = l.leaves.card + r.leaves.card :=
        Finset.card_union_of_disjoint hd
      have hpl := Finset.card_pos.mpr (leaves_nonempty l)
      have hpr := Finset.card_pos.mpr (leaves_nonempty r)
      by_cases hL : a ∈ l.leaves ∧ b ∈ l.leaves
      · have hi := hl hwl hL.1 hL.2
        simp only [pairDepth, if_pos hL]
        omega
      · by_cases hR : a ∈ r.leaves ∧ b ∈ r.leaves
        · have hi := hr hwr hR.1 hR.2
          simp only [pairDepth, if_neg hL, if_pos hR]
          omega
        · have hi := pair_card_two (.fork l r) a b hab ha hb
          simpa [pairDepth, hL, hR] using hi

end BalancedSTAR.RTree
