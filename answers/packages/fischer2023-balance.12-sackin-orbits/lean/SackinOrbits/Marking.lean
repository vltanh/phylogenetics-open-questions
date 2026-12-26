module

public import SackinOrbits.Results

public noncomputable section
namespace SackinOrbits

private theorem cons_word_eq {h : ℕ} {a b : Bool} {u v : Word h} :
    consWord a u = consWord b v ↔ a = b ∧ u = v :=
  @Fin.cons_inj h (fun _ => Bool) a b u v

private theorem child_marks_join {h : ℕ} (l r : Finset (Word h)) (b : Bool) :
    childMarks b (l.map (consWord false) ∪ r.map (consWord true)) =
      if b then r else l := by
  ext w
  cases b <;> simp [childMarks, Finset.mem_map, cons_word_eq]

private theorem disjoint_children {h : ℕ} (l r : Finset (Word h)) :
    Disjoint (l.map (consWord false)) (r.map (consWord true)) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, _, he⟩ := Finset.mem_map.mp hy
  exact Bool.noConfusion (cons_word_eq.mp he).1

private theorem marks_split {h : ℕ} (marks : Finset (Word (h+1))) :
    (childMarks false marks).map (consWord false) ∪
      (childMarks true marks).map (consWord true) = marks := by
  ext w
  constructor
  · simp only [Finset.mem_union, Finset.mem_map, childMarks, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rintro (⟨x, h, rfl⟩ | ⟨x, h, rfl⟩) <;> exact h
  · intro hw
    have hc : consWord (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    have ht : Fin.tail w ∈ childMarks (w 0) marks := by simpa [childMarks, hc]
    rcases Bool.eq_false_or_eq_true (w 0) with htrue | hfalse
    · rw [htrue] at ht hc
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, ht, hc⟩)
    · rw [hfalse] at ht hc
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, ht, hc⟩)

/-- Expanding the marked leaves adds exactly one leaf per mark and gives
the required two-depth profile. -/
theorem marked_tree_profile (h : ℕ) (marks : Finset (Word h)) :
    (markedTree h marks).leaves = 2^h + marks.card ∧ AtLevels h (markedTree h marks) := by
  induction h with
  | zero =>
    have hc := Finset.card_le_univ marks
    simp [Word] at hc
    by_cases hm : marks.card = 0
    · simp [markedTree, hm, Tree.leaves, AtLevels]
    · have hone : marks.card = 1 := by omega
      simp [markedTree, hone, Tree.leaves, AtLevels]
  | succ h ih =>
    have hl := ih (childMarks false marks)
    have hr := ih (childMarks true marks)
    refine ⟨?_, ⟨hl.2, hr.2⟩⟩
    have hcard := congrArg Finset.card (marks_split marks)
    rw [Finset.card_union_of_disjoint (disjoint_children _ _), Finset.card_map, Finset.card_map] at hcard
    simp only [markedTree, Tree.leaves, hl.1, hr.1, pow_succ]
    omega

/-- Every plane representative with the two-depth profile is obtained by
expanding a set of leaves of the perfect tree. -/
theorem marked_tree_surjective {h : ℕ} {t : Tree} (ht : AtLevels h t) :
    ∃ marks, markedTree h marks = t := by
  induction h generalizing t with
  | zero =>
    rcases ht with rfl | rfl
    · exact ⟨∅, by simp [markedTree]⟩
    · exact ⟨{fun _ => false}, by simp [markedTree]⟩
  | succ h ih =>
    cases t with
    | leaf => exact False.elim ht
    | fork l r =>
      obtain ⟨lm, hl⟩ := ih ht.1
      obtain ⟨rm, hr⟩ := ih ht.2
      refine ⟨lm.map (consWord false) ∪ rm.map (consWord true), ?_⟩
      simp [markedTree, child_marks_join, hl, hr]

/-- The marks-to-tree map surjects onto the minimizing non-plane codes.
The quotient correspondence between these codes and mark orbits is separate. -/
theorem minimum_codes_marked (n : ℕ) (hn : 0 < n) :
    minCodes n = {c | ∃ marks : Finset (Word n.log2),
      marks.card = n - 2^n.log2 ∧ (markedTree n.log2 marks).code = c} := by
  rw [minimum_codes_profile n hn]
  ext c
  have hl : 2^n.log2 ≤ n := Nat.log2_self_le (by omega)
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨t, hc, hn', ht⟩
    obtain ⟨marks, rfl⟩ := marked_tree_surjective ht
    refine ⟨marks, ?_, hc⟩
    have h := (marked_tree_profile _ marks).1
    omega
  · rintro ⟨marks, hm, hc⟩
    have ht := marked_tree_profile _ marks
    refine ⟨markedTree _ marks, hc, ?_, ht.2⟩
    omega

end SackinOrbits
