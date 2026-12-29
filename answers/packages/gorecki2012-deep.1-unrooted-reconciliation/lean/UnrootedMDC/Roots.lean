module

public import UnrootedMDC.Kernel

@[expose] public section

namespace UnrootedMDC.Tree

variable {α : Type} (p : α → Bool)

theorem rootsFrom_frontier (a b g : Tree α) (h : g ∈ rootsFrom a b) :
    rootFrontier p g = frontier p a b := by
  induction a generalizing b g with
  | leaf x =>
    simp only [rootsFrom, List.mem_singleton] at h
    subst g
    rfl
  | fork a c ia ic =>
    simp only [rootsFrom, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst g; rfl
    · rw [ia _ _ h]
      exact (frontier_rotate p a c b).symm
    · rw [ic _ _ h, ← frontier_rotate p c a b, frontier_fork_comm p c a b]

theorem rootings_frontier (a b g : Tree α) (h : g ∈ rootings a b) :
    rootFrontier p g = frontier p a b := by
  rcases List.mem_append.mp h with h | h
  · exact rootsFrom_frontier p a b g h
  · rw [rootsFrom_frontier p b a g h, frontier_comm]

theorem frontier_le_cover_rooting (a b g : Tree α) (h : g ∈ rootings a b) :
    frontier p a b ≤ cover p g := by
  rw [← rootings_frontier p a b g h]
  exact rootFrontier_le_cover p g

theorem rootsFrom_markedCount (a b g : Tree α) (h : g ∈ rootsFrom a b) :
    markedCount p g = markedCount p a + markedCount p b := by
  induction a generalizing b g with
  | leaf x =>
    simp only [rootsFrom, List.mem_singleton] at h
    subst g; rfl
  | fork a c ia ic =>
    simp only [rootsFrom, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst g; rfl
    · rw [ia _ _ h]; simp [markedCount, Nat.add_assoc]
    · rw [ic _ _ h]; simp [markedCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem rootings_markedCount (a b g : Tree α) (h : g ∈ rootings a b) :
    markedCount p g = markedCount p a + markedCount p b := by
  rcases List.mem_append.mp h with h | h
  · exact rootsFrom_markedCount p a b g h
  · rw [rootsFrom_markedCount p b a g h, Nat.add_comm]

theorem rootsFrom_leaves_perm (a b g : Tree α) (h : g ∈ rootsFrom a b) :
    g.leaves.Perm (a.leaves ++ b.leaves) := by
  induction a generalizing b g with
  | leaf x =>
    simp only [rootsFrom, List.mem_singleton] at h
    subst g
    exact List.Perm.refl _
  | fork a c ia ic =>
    simp only [rootsFrom, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst g; exact List.Perm.refl _
    · simpa [leaves, List.append_assoc] using ia _ _ h
    · have ih := ic _ _ h
      have hs : (c.leaves ++ (a.leaves ++ b.leaves)).Perm
          ((a.leaves ++ c.leaves) ++ b.leaves) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := c.leaves) (l₂ := a.leaves)).append_right b.leaves
      exact ih.trans hs

theorem rootings_leaves_perm (a b g : Tree α) (h : g ∈ rootings a b) :
    g.leaves.Perm (Tree.fork a b).leaves := by
  rcases List.mem_append.mp h with h | h
  · exact rootsFrom_leaves_perm a b g h
  · exact (rootsFrom_leaves_perm b a g h).trans List.perm_append_comm

theorem rootsFrom_is_fork (a b g : Tree α) (h : g ∈ rootsFrom a b) :
    ∃ x y, g = .fork x y := by
  induction a generalizing b g with
  | leaf x =>
    simp only [rootsFrom, List.mem_singleton] at h
    exact ⟨.leaf x, b, h⟩
  | fork a c ia ic =>
    simp only [rootsFrom, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact ⟨.fork a c, b, h⟩
    · exact ia _ _ h
    · exact ic _ _ h

theorem rootings_is_fork (a b g : Tree α) (h : g ∈ rootings a b) :
    ∃ x y, g = .fork x y := by
  rcases List.mem_append.mp h with h | h
  · exact rootsFrom_is_fork a b g h
  · exact rootsFrom_is_fork b a g h

theorem rootings_initial (a b : Tree α) : .fork a b ∈ rootings a b := by
  apply List.mem_append.mpr
  left
  cases a <;> simp [rootsFrom]

theorem rootsFrom_length (a b : Tree α) :
    (rootsFrom a b).length + 1 = 2 * a.leaves.length := by
  induction a generalizing b with
  | leaf x => simp [rootsFrom, leaves]
  | fork a c ia ic =>
    have ha := ia (.fork c b)
    have hc := ic (.fork a b)
    simp [rootsFrom, leaves]
    omega

theorem rootings_length (a b : Tree α) :
    (rootings a b).length + 2 = 2 * (a.leaves.length + b.leaves.length) := by
  have ha := rootsFrom_length a b
  have hb := rootsFrom_length b a
  simp only [rootings, List.length_append]
  omega

@[simp] theorem compl_compl : compl (compl p) = p := by
  funext x
  simp [compl]

theorem hits_compl_of_no_hits (t : Tree α) (h : hits p t = false) :
    hits (compl p) t = true := by
  induction t with
  | leaf x => simpa [hits, compl] using h
  | fork a b ia ib =>
    simp only [hits, Bool.or_eq_false_iff] at h
    simp [hits, ia h.1]

theorem top_compl_of_no_hits (t : Tree α) (h : hits p t = false) :
    top (compl p) t = true := by
  cases t with
  | leaf x => simpa [hits, top, compl] using h
  | fork a b =>
    simp only [hits, Bool.or_eq_false_iff] at h
    simp [top, hits_compl_of_no_hits p a h.1, hits_compl_of_no_hits p b h.2]

theorem good_compl_of_no_hits_right (a b : Tree α) (h : hits p b = false) :
    good (compl p) a b = true := by
  simp [good, top_compl_of_no_hits p b h]

theorem exists_good_pair_from (a b : Tree α)
    (ha : hits p a = true) (hb : hits p b = false) :
    ∃ g ∈ rootsFrom a b, rootGood p g = true ∧ rootGood (compl p) g = true := by
  induction a generalizing b with
  | leaf x =>
    refine ⟨.fork (.leaf x) b, ?_, ?_, ?_⟩
    · simp [rootsFrom]
    · change p x = true at ha
      simp [rootGood, good, top, hits, ha]
    · exact good_compl_of_no_hits_right p (.leaf x) b hb
  | fork a c ia ic =>
    cases ea : hits p a <;> cases ec : hits p c
    · simp [hits, ea, ec] at ha
    · have outside : hits p (.fork a b) = false := by simp [hits, ea, hb]
      obtain ⟨g, hg, hpg, hcg⟩ := ic (.fork a b) ec outside
      refine ⟨g, ?_, hpg, hcg⟩
      simp only [rootsFrom, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr hg)
    · have outside : hits p (.fork c b) = false := by simp [hits, ec, hb]
      obtain ⟨g, hg, hpg, hcg⟩ := ia (.fork c b) ea outside
      refine ⟨g, ?_, hpg, hcg⟩
      simp only [rootsFrom, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hg)
    · refine ⟨.fork (.fork a c) b, ?_, ?_, ?_⟩
      · simp [rootsFrom]
      · simp [rootGood, good, top, hits, ea, ec]
      · exact good_compl_of_no_hits_right p (.fork a c) b hb

/-- A constructive unbounded two-colour rooting theorem. -/
theorem exists_good_pair (a b : Tree α)
    (hp : hits p a || hits p b = true)
    (hn : hits (compl p) a || hits (compl p) b = true) :
    ∃ g ∈ rootings a b, rootGood p g = true ∧ rootGood (compl p) g = true := by
  cases ha : hits p a <;> cases hb : hits p b
  · simp [ha, hb] at hp
  · obtain ⟨g, hg, hpg, hng⟩ := exists_good_pair_from p b a hb ha
    exact ⟨g, List.mem_append.mpr (Or.inr hg), hpg, hng⟩
  · obtain ⟨g, hg, hpg, hng⟩ := exists_good_pair_from p a b ha hb
    exact ⟨g, List.mem_append.mpr (Or.inl hg), hpg, hng⟩
  · cases hna : hits (compl p) a <;> cases hnb : hits (compl p) b
    · simp [hna, hnb] at hn
    · obtain ⟨g, hg, hng, hpg⟩ := exists_good_pair_from (compl p) b a hnb hna
      exact ⟨g, List.mem_append.mpr (Or.inr hg), by simpa using hpg, hng⟩
    · obtain ⟨g, hg, hng, hpg⟩ := exists_good_pair_from (compl p) a b hna hnb
      exact ⟨g, List.mem_append.mpr (Or.inl hg), by simpa using hpg, hng⟩
    · exact ⟨.fork a b, rootings_initial a b, by simp [rootGood, good, ha, hb],
        by simp [rootGood, good, hna, hnb]⟩

theorem cover_eq_rootFrontier_of_rootGood (g : Tree α) (h : rootGood p g = true) :
    cover p g = rootFrontier p g := by
  cases g with
  | leaf x => simp [rootGood] at h
  | fork a b => exact cover_eq_frontier_of_good p a b h

theorem rootGood_mono {p q : α → Bool} (hpq : ColorLE p q) (g : Tree α)
    (h : rootGood p g = true) : rootGood q g = true := by
  cases g with
  | leaf x => simp [rootGood] at h
  | fork a b => exact good_mono hpq a b h

/-- Literal root optimization equals the complementary Steiner-hull formula. -/
theorem minimum_cover_hull (a b : Tree α)
    (hp : hits p a || hits p b = true)
    (hn : hits (compl p) a || hits (compl p) b = true) :
    ∃ g ∈ rootings a b,
      cover p g + 2 * (markedCount p a + markedCount p b) = edgeHull p a b + 3 ∧
      ∀ g' ∈ rootings a b, cover p g ≤ cover p g' := by
  obtain ⟨g, hg, hpg, _⟩ := exists_good_pair p a b hp hn
  have eq : cover p g = frontier p a b := by
    rw [cover_eq_rootFrontier_of_rootGood p g hpg, rootings_frontier p a b g hg]
  refine ⟨g, hg, ?_, ?_⟩
  · rw [eq]; exact frontier_count_edgeHull p a b hp
  · intro g' hg'
    rw [eq]
    exact frontier_le_cover_rooting p a b g' hg'

end UnrootedMDC.Tree
