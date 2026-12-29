import BetaRooting.Trees

namespace BetaRooting
namespace Tree
variable {α : Type}

lemma vertex_ratio {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (a c d : Tree α) :
    score p (fork a (fork c d)) / score p (fork c (fork a d)) =
      p (c.leaves + d.leaves) / p (a.leaves + d.leaves) := by
  have ha := ne_of_gt (score_pos hp a)
  have hc := ne_of_gt (score_pos hp c)
  have hd := ne_of_gt (score_pos hp d)
  have hp0 : ∀ n, p n ≠ 0 := fun n => ne_of_gt (hp n)
  simp only [score, leaves, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  field_simp [ha, hc, hd, hp0] <;> ring

/-- Central regime: at a degree-three vertex, the larger sector is preferred. -/
theorem central_sector_order {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (a c d : Tree α) (hac : a.leaves ≤ c.leaves) :
    score (psi b) (fork a (fork c d)) ≤ score (psi b) (fork c (fork a d)) := by
  have bp : 0 < b := by linarith
  have ha := leaves_pos a
  have hc := leaves_pos c
  have hd := leaves_pos d
  have hp : psi b (c.leaves + d.leaves) ≤ psi b (a.leaves + d.leaves) := by
    rcases eq_or_lt_of_le hac with h | h
    · rw [h]
    · exact le_of_lt (psi_order_central hb (by omega) (by omega))
  apply (div_le_one (score_pos (psi_pos bp) _)).mp
  rw [vertex_ratio (psi_pos bp)]
  exact (div_le_one (psi_pos bp _)).mpr hp

theorem central_sector_strict {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (a c d : Tree α) (hac : a.leaves < c.leaves) :
    score (psi b) (fork a (fork c d)) < score (psi b) (fork c (fork a d)) := by
  have bp : 0 < b := by linarith
  have ha := leaves_pos a
  have hd := leaves_pos d
  apply (div_lt_one (score_pos (psi_pos bp) _)).mp
  rw [vertex_ratio (psi_pos bp)]
  apply (div_lt_one (psi_pos bp _)).mpr
  exact psi_order_central hb (by omega) (by omega)

/-- Peripheral regime reverses every strict sector comparison. -/
theorem peripheral_sector_strict {b : ℝ} (hb : 0 < b) (hh : b < (1 : ℝ) / 2)
    (a c d : Tree α) (hac : a.leaves < c.leaves) :
    score (psi b) (fork c (fork a d)) < score (psi b) (fork a (fork c d)) := by
  have ha := leaves_pos a
  have hd := leaves_pos d
  apply (div_lt_one (score_pos (psi_pos hb) _)).mp
  rw [vertex_ratio (psi_pos hb)]
  apply (div_lt_one (psi_pos hb _)).mpr
  exact psi_order_peripheral hb hh (by omega) (by omega)

/-- Once a central-regime root points into a component no larger than its
complement, every edge further into that component has no higher score. -/
lemma central_branch_bound {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (side other : Tree α) (hs : side.leaves ≤ other.leaves) :
    ∀ t ∈ branchRootings side other,
      score (psi b) t ≤ score (psi b) (fork side other) := by
  have bp : 0 < b := by linarith
  induction side generalizing other with
  | leaf a =>
      intro t ht
      simp only [branchRootings, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      exact le_rfl
  | fork l r il ir =>
      intro t ht
      have hl := leaves_pos l
      have hr := leaves_pos r
      have ho := leaves_pos other
      have hs' : l.leaves + r.leaves ≤ other.leaves := hs
      simp only [branchRootings, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with (h | h) | h
      · subst t; exact le_rfl
      · have hchild := il (fork r other) (by simp only [leaves]; omega) t h
        have hmove : score (psi b) (fork l (fork r other)) <
            score (psi b) (fork (fork l r) other) := by
          apply (div_lt_one (score_pos (psi_pos bp) _)).mp
          rw [root_move_ratio (psi_pos bp)]
          apply (div_lt_one (psi_pos bp _)).mpr
          exact psi_order_central hb (by omega) (by omega)
        exact le_trans hchild (le_of_lt hmove)
      · have hchild := ir (fork l other) (by simp only [leaves]; omega) t h
        have hmove : score (psi b) (fork r (fork l other)) <
            score (psi b) (fork (fork l r) other) := by
          have hswap : score (psi b) (fork (fork r l) other) =
              score (psi b) (fork (fork l r) other) := by
            simp only [score, leaves, Nat.add_comm]; ring
          rw [← hswap]
          apply (div_lt_one (score_pos (psi_pos bp) _)).mp
          rw [root_move_ratio (psi_pos bp)]
          apply (div_lt_one (psi_pos bp _)).mpr
          exact psi_order_central hb (by omega) (by omega)
        exact le_trans hchild (le_of_lt hmove)

/-- A largest sector at a centroid gives a globally optimal root edge.
The hypotheses are the directly checkable leaf-count centroid conditions. -/
theorem centroid_root_maximum {b : ℝ} (hb : (1 : ℝ) / 2 < b)
    (a c d : Tree α)
    (hac : c.leaves ≤ a.leaves) (had : d.leaves ≤ a.leaves)
    (hcent : a.leaves ≤ c.leaves + d.leaves) :
    ∀ t ∈ allRootings a (fork c d),
      score (psi b) t ≤ score (psi b) (fork a (fork c d)) := by
  intro t ht
  have ha := leaves_pos a
  have hc := leaves_pos c
  have hd := leaves_pos d
  simp only [allRootings, branchRootings, List.singleton_append, List.tail_cons,
    List.mem_append] at ht
  rcases ht with ht | ht
  · exact central_branch_bound hb a (fork c d) hcent t ht
  · rw [List.cons_append, List.tail_cons, List.mem_append] at ht
    rcases ht with ht | ht
    · have h0 := central_branch_bound hb c (fork d a) (by simp only [leaves]; omega) t ht
      have h1 := central_sector_order hb c a d hac
      have heq : score (psi b) (fork c (fork d a)) =
          score (psi b) (fork c (fork a d)) := by
        simp only [score, leaves, Nat.add_comm]; ring
      rw [heq] at h0
      exact le_trans h0 h1
    · have h0 := central_branch_bound hb d (fork c a) (by simp only [leaves]; omega) t ht
      have h1 := central_sector_order hb d a c had
      have heq1 : score (psi b) (fork d (fork c a)) =
          score (psi b) (fork d (fork a c)) := by
        simp only [score, leaves, Nat.add_comm]; ring
      have heq2 : score (psi b) (fork a (fork d c)) =
          score (psi b) (fork a (fork c d)) := by
        simp only [score, leaves, Nat.add_comm]; ring
      rw [heq1] at h0
      rw [heq2] at h1
      exact le_trans h0 h1

/-- Every internal root edge in the peripheral regime admits an improving
adjacent root move. Thus a globally maximizing edge must be pendant. -/
theorem interior_root_improves {b : ℝ} (hb : 0 < b) (hh : b < (1 : ℝ) / 2)
    (a c d e : Tree α) :
    score (psi b) (fork (fork a c) (fork d e)) <
        score (psi b) (fork a (fork c (fork d e))) ∨
    score (psi b) (fork (fork a c) (fork d e)) <
        score (psi b) (fork d (fork e (fork a c))) := by
  have ha := leaves_pos a
  have hc := leaves_pos c
  have hd := leaves_pos d
  have he := leaves_pos e
  rcases le_total (a.leaves + c.leaves) (d.leaves + e.leaves) with h | h
  · left
    apply (one_lt_div (score_pos (psi_pos hb) _)).mp
    rw [root_move_ratio (psi_pos hb)]
    apply (one_lt_div (psi_pos hb _)).mpr
    exact psi_order_peripheral hb hh (by omega) (by simp only [leaves]; omega)
  · right
    rw [score_swap (psi b) (fork a c) (fork d e)]
    apply (one_lt_div (score_pos (psi_pos hb) _)).mp
    rw [root_move_ratio (psi_pos hb)]
    apply (one_lt_div (psi_pos hb _)).mpr
    exact psi_order_peripheral hb hh (by omega) (by simp only [leaves]; omega)

end Tree
end BetaRooting
