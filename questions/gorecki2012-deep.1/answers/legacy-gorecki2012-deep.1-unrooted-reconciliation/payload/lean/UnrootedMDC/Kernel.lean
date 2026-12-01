module

public import UnrootedMDC.Defs

@[expose] public section

namespace UnrootedMDC.Tree

variable {α : Type} (p : α → Bool)

theorem cover_eq_one_of_no_hits (t : Tree α) (h : hits p t = false) :
    cover p t = 1 := by
  cases t with
  | leaf x => simp only [hits] at h; simp [cover, h]
  | fork a b => change (hits p a || hits p b) = false at h; simp [cover, h]

theorem markedCount_eq_zero_of_no_hits (t : Tree α) (h : hits p t = false) :
    markedCount p t = 0 := by
  induction t with
  | leaf x => simp only [hits] at h; simp [markedCount, h]
  | fork a b ia ib =>
    simp only [hits, Bool.or_eq_false_iff] at h
    simp [markedCount, ia h.1, ib h.2]

theorem cover_count_span (t : Tree α) (h : hits p t = true) :
    cover p t + 2 * markedCount p t = span p t + 2 := by
  induction t with
  | leaf x => simp [hits] at h; simp [cover, markedCount, span, h]
  | fork a b ia ib =>
    cases ha : hits p a <;> cases hb : hits p b
    · simp [hits, ha, hb] at h
    · have ca := cover_eq_one_of_no_hits p a ha
      have na := markedCount_eq_zero_of_no_hits p a ha
      have ih := ib hb
      simp [cover, span, markedCount, ha, hb, ca, na]
      omega
    · have cb := cover_eq_one_of_no_hits p b hb
      have nb := markedCount_eq_zero_of_no_hits p b hb
      have ih := ia ha
      simp [cover, span, markedCount, ha, hb, cb, nb]
      omega
    · have ihA := ia ha
      have ihB := ib hb
      simp [cover, span, markedCount, ha, hb]
      omega

theorem rim_count_hull (t : Tree α) (h : hits p t = true) :
    rim p t + 2 * markedCount p t = hull p t + 3 := by
  induction t with
  | leaf x => simp [hits] at h; simp [rim, markedCount, hull, h]
  | fork a b ia ib =>
    cases ha : hits p a <;> cases hb : hits p b
    · simp [hits, ha, hb] at h
    · have na := markedCount_eq_zero_of_no_hits p a ha
      simpa [rim, hull, markedCount, ha, hb, na] using ib hb
    · have nb := markedCount_eq_zero_of_no_hits p b hb
      simpa [rim, hull, markedCount, ha, hb, nb] using ia ha
    · have hA := cover_count_span p a ha
      have hB := cover_count_span p b hb
      simp [rim, hull, markedCount, ha, hb]
      omega

theorem frontier_count_edgeHull (a b : Tree α)
    (h : hits p a || hits p b = true) :
    frontier p a b + 2 * (markedCount p a + markedCount p b) =
      edgeHull p a b + 3 := by
  cases ha : hits p a <;> cases hb : hits p b
  · simp [ha, hb] at h
  · have na := markedCount_eq_zero_of_no_hits p a ha
    simpa [frontier, edgeHull, ha, hb, na] using rim_count_hull p b hb
  · have nb := markedCount_eq_zero_of_no_hits p b hb
    simpa [frontier, edgeHull, ha, hb, nb] using rim_count_hull p a ha
  · have hA := cover_count_span p a ha
    have hB := cover_count_span p b hb
    simp [frontier, edgeHull, ha, hb]
    omega

theorem rim_le_cover_add_one (t : Tree α) : rim p t ≤ cover p t + 1 := by
  induction t with
  | leaf x => cases h : p x <;> simp [rim, cover, h]
  | fork a b ia ib =>
    cases ha : hits p a <;> cases hb : hits p b
    · have cb := cover_eq_one_of_no_hits p b hb
      simp [rim, cover, ha, hb]
      omega
    · simp [rim, cover, ha, hb]; omega
    · simp [rim, cover, ha, hb]; omega
    · simp [rim, cover, ha, hb]

theorem frontier_le_cover (a b : Tree α) : frontier p a b ≤ cover p (.fork a b) := by
  have ha := rim_le_cover_add_one p a
  have hb := rim_le_cover_add_one p b
  cases ea : hits p a <;> cases eb : hits p b
  · simp [frontier, cover, ea, eb]
  · have ca := cover_eq_one_of_no_hits p a ea
    simp [frontier, cover, ea, eb, ca]
    omega
  · have cb := cover_eq_one_of_no_hits p b eb
    simp [frontier, cover, ea, eb, cb]
    omega
  · simp [frontier, cover, ea, eb]

theorem rootFrontier_le_cover (t : Tree α) : rootFrontier p t ≤ cover p t := by
  cases t with
  | leaf x => simp [rootFrontier]
  | fork a b => exact frontier_le_cover p a b

theorem frontier_comm (a b : Tree α) : frontier p a b = frontier p b a := by
  cases ha : hits p a <;> cases hb : hits p b <;>
    simp [frontier, ha, hb, Nat.add_comm]

theorem frontier_rotate (a b c : Tree α) :
    frontier p (.fork a b) c = frontier p a (.fork b c) := by
  cases ha : hits p a <;> cases hb : hits p b <;> cases hc : hits p c <;>
    simp [frontier, hits, rim, cover, ha, hb, hc,
      cover_eq_one_of_no_hits p a, cover_eq_one_of_no_hits p b,
      cover_eq_one_of_no_hits p c, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem frontier_fork_comm (a b c : Tree α) :
    frontier p (.fork a b) c = frontier p (.fork b a) c := by
  cases ha : hits p a <;> cases hb : hits p b <;> cases hc : hits p c <;>
    simp [frontier, hits, rim, cover, ha, hb, hc, Nat.add_comm]

theorem top_hits (t : Tree α) (h : top p t = true) : hits p t = true := by
  cases t with
  | leaf x => exact h
  | fork a b =>
    cases ha : hits p a <;> cases hb : hits p b <;>
      simp_all [top, hits]

theorem rim_eq_cover_add_one_of_top (t : Tree α) (h : top p t = true) :
    rim p t = cover p t + 1 := by
  cases t with
  | leaf x => simp only [top] at h; simp [rim, cover, h]
  | fork a b =>
    cases ha : hits p a <;> cases hb : hits p b <;>
      simp_all [top, rim, cover]

theorem cover_eq_frontier_of_good (a b : Tree α) (h : good p a b = true) :
    cover p (.fork a b) = frontier p a b := by
  cases ha : hits p a <;> cases hb : hits p b
  · have ta : top p a = false := by
      cases e : top p a
      · rfl
      · have := top_hits p a e; simp_all
    have tb : top p b = false := by
      cases e : top p b
      · rfl
      · have := top_hits p b e; simp_all
    simp [good, ha, hb, ta, tb] at h
  · have ta : top p a = false := by
      cases e : top p a
      · rfl
      · have := top_hits p a e; simp_all
    have tb : top p b = true := by simpa [good, ha, hb, ta] using h
    have rb := rim_eq_cover_add_one_of_top p b tb
    have ca := cover_eq_one_of_no_hits p a ha
    simp [cover, frontier, ha, hb, ca, rb, Nat.add_comm]
  · have tb : top p b = false := by
      cases e : top p b
      · rfl
      · have := top_hits p b e; simp_all
    have ta : top p a = true := by simpa [good, ha, hb, tb] using h
    have ra := rim_eq_cover_add_one_of_top p a ta
    have cb := cover_eq_one_of_no_hits p b hb
    simp [cover, frontier, ha, hb, cb, ra]
  · simp [cover, frontier, ha, hb]

theorem good_comm (a b : Tree α) : good p a b = good p b a := by
  simp [good, Bool.and_comm, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem hits_mono {p q : α → Bool} (hpq : ColorLE p q) (t : Tree α)
    (h : hits p t = true) : hits q t = true := by
  induction t with
  | leaf x => exact hpq x h
  | fork a b ia ib =>
    simp only [hits, Bool.or_eq_true] at h ⊢
    exact h.elim (fun ha => Or.inl (ia ha)) (fun hb => Or.inr (ib hb))

theorem top_mono {p q : α → Bool} (hpq : ColorLE p q) (t : Tree α)
    (h : top p t = true) : top q t = true := by
  cases t with
  | leaf x => exact hpq x h
  | fork a b =>
    simp only [top, Bool.and_eq_true] at h ⊢
    exact ⟨hits_mono hpq a h.1, hits_mono hpq b h.2⟩

theorem good_mono {p q : α → Bool} (hpq : ColorLE p q) (a b : Tree α)
    (h : good p a b = true) : good q a b = true := by
  simp only [good, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (hab | ha) | hb
  · exact Or.inl (Or.inl ⟨hits_mono hpq a hab.1, hits_mono hpq b hab.2⟩)
  · exact Or.inl (Or.inr (top_mono hpq a ha))
  · exact Or.inr (top_mono hpq b hb)

end UnrootedMDC.Tree
