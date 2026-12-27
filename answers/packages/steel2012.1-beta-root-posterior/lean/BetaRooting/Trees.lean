import BetaRooting.Normalizer

namespace BetaRooting
namespace Tree
variable {α : Type}

lemma leaves_pos (t : Tree α) : 0 < t.leaves := by
  induction t with
  | leaf _ => simp [leaves]
  | fork l r il ir => simp only [leaves]; omega

lemma score_pos {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (t : Tree α) :
    0 < score p t := by
  induction t with
  | leaf _ => simp [score]
  | fork l r il ir => simp only [score]; exact mul_pos (mul_pos (hp _) il) ir

lemma score_swap (p : ℕ → ℝ) (a c : Tree α) :
    score p (fork a c) = score p (fork c a) := by
  simp only [score, Nat.add_comm]
  ring

lemma score_congr_internal {p q : ℕ → ℝ}
    (h : ∀ n, 2 ≤ n → p n = q n) (t : Tree α) : score p t = score q t := by
  induction t with
  | leaf _ => rfl
  | fork l r il ir =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      simp only [score, il, ir, h (l.leaves + r.leaves) (by omega)]

/-- A rooted binary tree with n leaves has n-1 score factors. -/
theorem score_constant (q : ℝ) (t : Tree α) :
    score (fun _ => q) t = q ^ (t.leaves - 1) := by
  induction t with
  | leaf _ => simp [score, leaves]
  | fork l r il ir =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      have he : l.leaves + r.leaves - 1 = (l.leaves - 1) + (r.leaves - 1) + 1 := by
        omega
      simp only [score, leaves, il, ir]
      rw [he, pow_succ, pow_add]
      ring

theorem score_pda (t : Tree α) :
    score (psi (1 / 2)) t = (1 / 2 : ℝ) ^ (t.leaves - 1) := by
  have hp : ∀ n, 2 ≤ n → psi (1 / 2) n = (1 / 2 : ℝ) := by
    intro n hn
    simp only [psi, not_lt.mpr hn, if_false, psiIndex_pda]
  calc
    score (psi (1 / 2)) t = score (fun _ => (1 / 2 : ℝ)) t :=
      score_congr_internal hp t
    _ = (1 / 2 : ℝ) ^ (t.leaves - 1) := score_constant _ t

/-- Telescoping exposes the full labelled-tree Gibbs likelihood. -/
theorem mass_score (w z : ℕ → ℝ) (hw1 : w 1 = 1)
    (hw : ∀ n, 0 < n → w n ≠ 0)
    (hz : ∀ n, 2 ≤ n → z n ≠ 0) (t : Tree α) :
    mass w z t = score (fun n => w n / z n) t / w t.leaves := by
  induction t with
  | leaf _ => simp [mass, score, leaves, hw1]
  | fork l r il ir =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      simp only [mass, score, leaves, il, ir]
      field_simp [hw _ hl, hw _ hr, hw (l.leaves + r.leaves) (by omega),
        hz (l.leaves + r.leaves) (by omega)] <;> ring

theorem beta_mass_score {b : ℝ} (hb : 0 < b) (t : Tree α) :
    mass (weight b) (normalizer b) t = score (psi b) t / weight b t.leaves := by
  have hw : ∀ n, 0 < n → weight b n ≠ 0 := by
    intro n hn
    exact ne_of_gt (rising_pos hb _)
  have hz : ∀ n, 2 ≤ n → normalizer b n ≠ 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + k = k + 2 by omega, normalizer_index]
    exact ne_of_gt (normalizerIndex_pos hb k)
  rw [mass_score (weight b) (normalizer b) (by simp [weight, rising]) hw hz]
  rw [score_congr_internal (fun n hn => (psi_ratio hb hn).symm)]

/-- Moving the root across one degree-three vertex only changes one factor. -/
theorem root_move_ratio {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (a c d : Tree α) :
    score p (fork a (fork c d)) / score p (fork (fork a c) d) =
      p (c.leaves + d.leaves) / p (a.leaves + c.leaves) := by
  have ha := ne_of_gt (score_pos hp a)
  have hc := ne_of_gt (score_pos hp c)
  have hd := ne_of_gt (score_pos hp d)
  simp only [score, leaves, Nat.add_assoc]
  field_simp [ha, hc, hd, fun n => ne_of_gt (hp n)] <;> ring

lemma child_scale {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (a c d t : Tree α) (current : ℝ) :
    (current * p (c.leaves + d.leaves) / p (a.leaves + c.leaves)) *
      score p t / score p (fork a (fork c d)) =
    current * score p t / score p (fork (fork a c) d) := by
  have ha := ne_of_gt (score_pos hp a)
  have hc := ne_of_gt (score_pos hp c)
  have hd := ne_of_gt (score_pos hp d)
  simp only [score, leaves, Nat.add_assoc]
  field_simp [ha, hc, hd, fun n => ne_of_gt (hp n)] <;> ring

/-- Every propagated value equals the corresponding literal rooted-tree score. -/
theorem branchScores_correct {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (side other : Tree α) (current : ℝ) :
    branchScores p side other current =
      (branchRootings side other).map
        (fun t => current * score p t / score p (fork side other)) := by
  induction side generalizing other current with
  | leaf a =>
      simp only [branchScores, branchRootings, List.map_cons, List.map_nil]
      have h := ne_of_gt (score_pos hp (fork (leaf a) other))
      congr 1
      field_simp [h]
  | fork l r il ir =>
      simp only [branchScores, branchRootings, List.map_append, List.map_cons, List.map_nil,
        il, ir]
      have h := ne_of_gt (score_pos hp (fork (fork l r) other))
      have hroot : current * score p (fork (fork l r) other) /
          score p (fork (fork l r) other) = current := by field_simp [h]
      rw [hroot]
      simp only [List.singleton_append, List.cons_append, List.nil_append]
      congr 1
      congr 1
      · apply List.map_congr_left
        intro t ht
        exact child_scale hp l r other t current
      · apply List.map_congr_left
        intro t ht
        have hswap : score p (fork (fork r l) other) =
            score p (fork (fork l r) other) := by
          simp only [score, leaves, Nat.add_comm]
          ring
        simpa only [Nat.add_comm, hswap] using child_scale hp r l other t current


lemma branchRootings_leaves (side other t : Tree α)
    (ht : t ∈ branchRootings side other) : t.leaves = side.leaves + other.leaves := by
  induction side generalizing other t with
  | leaf a =>
      simp only [branchRootings, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst t
      rfl
  | fork l r il ir =>
      simp only [branchRootings, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with (h | h) | h
      · subst t; rfl
      · have hi := il (fork r other) t h
        simp only [leaves] at hi ⊢
        omega
      · have hi := ir (fork l other) t h
        simp only [leaves] at hi ⊢
        omega

theorem allRootings_leaves (l r t : Tree α) (ht : t ∈ allRootings l r) :
    t.leaves = l.leaves + r.leaves := by
  rcases List.mem_append.mp ht with h | h
  · exact branchRootings_leaves l r t h
  · have hi := branchRootings_leaves r l t (List.mem_of_mem_tail h)
    omega

lemma branchRootings_length (side other : Tree α) :
    (branchRootings side other).length + 1 = 2 * side.leaves := by
  induction side generalizing other with
  | leaf a => simp [branchRootings, leaves]
  | fork l r il ir =>
      have hl := il (fork r other)
      have hr := ir (fork l other)
      simp only [branchRootings, List.length_append, List.length_cons, List.length_nil, leaves]
      omega

theorem allRootings_count (l r : Tree α) :
    (allRootings l r).length + 3 = 2 * (l.leaves + r.leaves) := by
  have hl := branchRootings_length l r
  have hr := branchRootings_length r l
  have hpos : 0 < (branchRootings r l).length := by
    have hp := leaves_pos r
    omega
  simp only [allRootings, List.length_append, List.length_tail]
  omega

/-- One starting score suffices; no absolute likelihood needs to be multiplied. -/
theorem allScores_correct {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (l r : Tree α) :
    allScores p l r = (allRootings l r).map
      (fun t => score p t / score p (fork l r)) := by
  simp only [allScores, allRootings, branchScores_correct hp, one_mul,
    List.map_append, List.map_tail, score_swap p r l]

end Tree
end BetaRooting
