import LeafVariance.PdaTrees

namespace LeafVariance

theorem Tree.leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [Tree.leaves]
  | fork l r hl hr => simp only [Tree.leaves]; omega

/-- Every ordered full binary tree occurs in the enumeration at its leaf count. -/
theorem planeTrees_complete (t : Tree) : t ∈ planeTrees t.leaves := by
  classical
  induction t with
  | leaf => simp [Tree.leaves, planeTrees]
  | fork l r hl hr =>
      have pl := Tree.leaves_pos l
      have pr := Tree.leaves_pos r
      let m := l.leaves + r.leaves - 2
      have total : l.leaves + r.leaves = m + 2 := by dsimp [m]; omega
      have member : (l.leaves, r.leaves) ∈ Finset.HasAntidiagonal.antidiagonal (m + 2) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr total
      rw [Tree.leaves, total, planeTrees]
      apply List.mem_flatMap.mpr
      refine ⟨⟨(l.leaves, r.leaves), member⟩, by simp, ?_⟩
      split_ifs with positive
      · exact List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
      · exact False.elim (positive ⟨pl, pr⟩)

/-- Exact support of the finite enumeration, including the empty n=0 case. -/
theorem mem_planeTrees_iff (n : ℕ) (t : Tree) :
    t ∈ planeTrees n ↔ t.leaves = n := by
  constructor
  · exact planeTrees_leaves n t
  · intro equal
    rw [← equal]
    exact planeTrees_complete t

/-- Injective ordered grafting preserves duplicate-free child lists. -/
theorem forkLists_nodup (left right : List Tree)
    (hl : left.Nodup) (hr : right.Nodup) :
    (left.flatMap fun l => right.map fun r => Tree.fork l r).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro l _
    apply hr.map
    intro a b equal
    injection equal <;> assumption
  · apply hl.pairwise_of_forall_ne
    intro l _ l' _ different
    intro t ht ht'
    obtain ⟨r, _, eq⟩ := List.mem_map.mp ht
    obtain ⟨r', _, eq'⟩ := List.mem_map.mp ht'
    have same : Tree.fork l r = Tree.fork l' r' := eq.trans eq'.symm
    have first : l = l' := by injection same <;> assumption
    exact different first

/-- Each ordered full binary tree occurs exactly once: distinct antidiagonal
indices have distinct child leaf counts, and grafting is injective in both
ordered children. Thus averaging over planeTrees is uniform on actual trees. -/
theorem planeTrees_nodup (n : ℕ) : (planeTrees n).Nodup := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | (_ | n)
      · simp [planeTrees]
      · simp [planeTrees]
      · rw [planeTrees]
        apply List.nodup_flatMap.mpr
        constructor
        · intro p _
          have total := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property
          split_ifs with positive
          · exact forkLists_nodup _ _
              (ih p.val.1 (by omega)) (ih p.val.2 (by omega))
          · exact List.nodup_nil
        · apply ((Finset.HasAntidiagonal.antidiagonal (n+2)).attach.nodup_toList).pairwise_of_forall_ne
          intro p _ q _ different
          intro t ht hu
          dsimp only at ht hu
          split_ifs at ht with positiveP
          · split_ifs at hu with positiveQ
            · obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
              obtain ⟨r, hr, eq⟩ := List.mem_map.mp ht
              obtain ⟨l', hl', hu⟩ := List.mem_flatMap.mp hu
              obtain ⟨r', hr', eq'⟩ := List.mem_map.mp hu
              have same : Tree.fork l r = Tree.fork l' r' := eq.trans eq'.symm
              have leftEq : l = l' := by injection same <;> assumption
              have rightEq : r = r' := by injection same <;> assumption
              have nl := planeTrees_leaves p.val.1 l hl
              have nr := planeTrees_leaves p.val.2 r hr
              have nl' := planeTrees_leaves q.val.1 l' hl'
              have nr' := planeTrees_leaves q.val.2 r' hr'
              apply different
              apply Subtype.ext
              apply Prod.ext
              · rw [← nl, ← nl', leftEq]
              · rw [← nr, ← nr', rightEq]
            · simp at hu
          · simp at ht

end LeafVariance
