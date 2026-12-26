import MedianObstruction.Core

noncomputable section

namespace MedianObstruction

lemma three_residuals_lower {h r : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (a b : ℝ) :
    h ≤ residual a b (center h) + residual a b (down r) + residual a b (left r) := by
  have nA := residual_nonneg a b (center h)
  have nQ := residual_nonneg a b (down r)
  have nR := residual_nonneg a b (left r)
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hA : h ≤ residual a b (center h) := by
        change h ≤ gap (-h - a) (-h - b)
        rw [gap_zero_top (by linarith) (by linarith)]
        exact le_min (by linarith) (by linarith)
      linarith
    · have hA : h + b ≤ residual a b (center h) := by
        unfold residual center gap
        exact le_trans (le_min (by dsimp; linarith) (by dsimp; linarith))
          (le_max_left _ _)
      have hR : -b ≤ residual a b (left r) := by
        simp only [residual, left, down, zero_sub]
        rw [gap_y_top (by linarith) (by linarith)]
        exact le_min (by linarith) (by linarith)
      linarith
  · by_cases hb : 0 ≤ b
    · have hA : h + a ≤ residual a b (center h) := by
        unfold residual center gap
        exact le_trans (le_min (by dsimp; linarith) (by dsimp; linarith))
          (le_max_left _ _)
      have hQ : -a ≤ residual a b (down r) := by
        simp only [residual, left, down, zero_sub]
        rw [gap_x_top (by linarith) (by linarith)]
        exact le_min (by linarith) (by linarith)
      linarith
    · by_cases hab : a ≤ b
      · by_cases hah : a ≤ -h
        · have hQ : h ≤ residual a b (down r) := by
            simp only [residual, left, down, zero_sub]
            rw [gap_x_top (by linarith) (by linarith)]
            exact le_min (by linarith) (by linarith)
          linarith
        · have hA : h + a ≤ residual a b (center h) := by
            unfold residual center gap
            exact le_trans (le_min (by dsimp; linarith) (by dsimp; linarith))
              (le_max_left _ _)
          have hQ : -a ≤ residual a b (down r) := by
            simp only [residual, left, down, zero_sub]
            rw [gap_x_top (by linarith) (by linarith)]
            exact le_min (by linarith) (by linarith)
          linarith
      · by_cases hbh : b ≤ -h
        · have hR : h ≤ residual a b (left r) := by
            simp only [residual, left, down, zero_sub]
            rw [gap_y_top (by linarith) (by linarith)]
            exact le_min (by linarith) (by linarith)
          linarith
        · have hA : h + b ≤ residual a b (center h) := by
            unfold residual center gap
            exact le_trans (le_min (by dsimp; linarith) (by dsimp; linarith))
              (le_max_left _ _)
          have hR : -b ≤ residual a b (left r) := by
            simp only [residual, left, down, zero_sub]
            rw [gap_y_top (by linarith) (by linarith)]
            exact le_min (by linarith) (by linarith)
          linarith

theorem line_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (a b : ℝ) :
    h ≤ lineLoss h r s a b := by
  have h3 := three_residuals_lower hh hr a b
  have hQ := residual_nonneg a b (down s)
  have hR := residual_nonneg a b (left s)
  norm_num [lineLoss, total, sample] at *
  linarith

theorem centered_line_lower {h r s a b : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (hon : OnLine a b (center h)) : 2 * h ≤ lineLoss h r s a b := by
  have nA := residual_nonneg a b (center h)
  have nQ := residual_nonneg a b (down r)
  have nS := residual_nonneg a b (down s)
  have nR := residual_nonneg a b (left r)
  have nT := residual_nonneg a b (left s)
  change (-h = a ∧ -h ≤ b) ∨ (-h = b ∧ -h ≤ a) ∨
    (-h - a = -h - b ∧ a ≤ -h) at hon
  rcases hon with ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨hab, ha⟩
  · have hQ : h ≤ residual a b (down r) := by
      simp only [residual, left, down, zero_sub]
      rw [gap_x_top (by linarith) (by linarith)]
      exact le_min (by linarith) (by linarith)
    have hS : h ≤ residual a b (down s) := by
      simp only [residual, left, down, zero_sub]
      rw [gap_x_top (by linarith) (by linarith)]
      exact le_min (by linarith) (by linarith)
    norm_num [lineLoss, total, sample] at *
    linarith
  · have hR : h ≤ residual a b (left r) := by
      simp only [residual, left, down, zero_sub]
      rw [gap_y_top (by linarith) (by linarith)]
      exact le_min (by linarith) (by linarith)
    have hT : h ≤ residual a b (left s) := by
      simp only [residual, left, down, zero_sub]
      rw [gap_y_top (by linarith) (by linarith)]
      exact le_min (by linarith) (by linarith)
    norm_num [lineLoss, total, sample] at *
    linarith
  · have hQ : h ≤ residual a b (down r) := by
      simp only [residual, left, down, zero_sub]
      rw [gap_x_top (by linarith) (by linarith)]
      exact le_min (by linarith) (by linarith)
    have hS : h ≤ residual a b (down s) := by
      simp only [residual, left, down, zero_sub]
      rw [gap_x_top (by linarith) (by linarith)]
      exact le_min (by linarith) (by linarith)
    norm_num [lineLoss, total, sample] at *
    linarith

private def vec (p : Point) : Fin 3 → ℝ := ![0, p.1, p.2]

private def NoUniqueMax (v : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ v i ≤ v j

private lemma noUnique_add {v : Fin 3 → ℝ} (hv : NoUniqueMax v) (c : ℝ) :
    NoUniqueMax (fun i => v i + c) := by
  intro i
  obtain ⟨j, hj, hij⟩ := hv i
  exact ⟨j, hj, by dsimp; linarith⟩

private lemma noUnique_max {v w : Fin 3 → ℝ}
    (hv : NoUniqueMax v) (hw : NoUniqueMax w) :
    NoUniqueMax (fun i => max (v i) (w i)) := by
  intro i
  rcases le_total (v i) (w i) with hi | hi
  · obtain ⟨j, hj, hij⟩ := hw i
    exact ⟨j, hj, by
      dsimp only
      rw [max_eq_right hi]
      exact le_trans hij (le_max_right _ _)⟩
  · obtain ⟨j, hj, hij⟩ := hv i
    exact ⟨j, hj, by
      dsimp only
      rw [max_eq_left hi]
      exact le_trans hij (le_max_left _ _)⟩

private def cross (p q : Point) : Fin 3 → ℝ :=
  ![max (p.1 + q.2) (p.2 + q.1), max p.2 q.2, max p.1 q.1]

private lemma cross_contains_left (p q : Point) :
    NoUniqueMax (fun i => vec p i + cross p q i) := by
  intro i
  fin_cases i
  · rcases le_total (p.1 + q.2) (p.2 + q.1) with h | h
    · refine ⟨2, by decide, ?_⟩
      have hm := le_max_right p.1 q.1
      simpa [vec, cross, max_eq_right h] using (show p.2 + q.1 ≤ p.2 + max p.1 q.1 by linarith)
    · refine ⟨1, by decide, ?_⟩
      have hm := le_max_right p.2 q.2
      simpa [vec, cross, max_eq_left h] using (show p.1 + q.2 ≤ p.1 + max p.2 q.2 by linarith)
  · rcases le_total p.2 q.2 with h | h
    · refine ⟨0, by decide, ?_⟩
      simpa [vec, cross, max_eq_right h] using (le_max_left (p.1 + q.2) (p.2 + q.1))
    · refine ⟨2, by decide, ?_⟩
      have hm := le_max_left p.1 q.1
      simpa [vec, cross, max_eq_left h] using (show p.1 + p.2 ≤ p.2 + max p.1 q.1 by linarith)
  · rcases le_total p.1 q.1 with h | h
    · refine ⟨0, by decide, ?_⟩
      simpa [vec, cross, max_eq_right h] using (le_max_right (p.1 + q.2) (p.2 + q.1))
    · refine ⟨1, by decide, ?_⟩
      have hm := le_max_left p.2 q.2
      simpa [vec, cross, max_eq_left h] using (show p.2 + p.1 ≤ p.1 + max p.2 q.2 by linarith)

private lemma cross_symm (p q : Point) : cross p q = cross q p := by
  funext i
  fin_cases i <;> simp [cross, add_comm, max_comm]

private lemma mix_vec (p q : Point) (t : ℝ) (i : Fin 3) :
    vec (mix p q t) i = max (vec p i + t) (vec q i) - max t 0 := by
  fin_cases i <;> simp [vec, mix]

private lemma noUnique_mix (p q : Point) (t : ℝ) :
    NoUniqueMax (fun i => vec (mix p q t) i + cross p q i) := by
  have hp := noUnique_add (cross_contains_left p q) t
  have hq : NoUniqueMax (fun i => vec q i + cross p q i) := by
    rw [cross_symm p q]
    exact cross_contains_left q p
  have hm := noUnique_add (noUnique_max hp hq) (- max t 0)
  have heq : (fun i => vec (mix p q t) i + cross p q i) =
      (fun i => max ((vec p i + cross p q i) + t) (vec q i + cross p q i) + -max t 0) := by
    funext i
    rw [mix_vec]
    rw [show (vec p i + cross p q i) + t = (vec p i + t) + cross p q i by ring]
    rw [max_shift]
    ring
  rw [heq]
  exact hm

private lemma line_of_noUnique (w : Fin 3 → ℝ) (p : Point)
    (hp : NoUniqueMax (fun i => vec p i + w i)) :
    OnLine (w 0 - w 1) (w 0 - w 2) p := by
  obtain ⟨i, hi, h0⟩ := hp 0
  obtain ⟨j, hj, h1⟩ := hp 1
  obtain ⟨k, hk, h2⟩ := hp 2
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals (try norm_num [vec] at hi)
  all_goals (try norm_num [vec] at hj)
  all_goals (try norm_num [vec] at hk)
  all_goals (try norm_num [vec] at h0)
  all_goals (try norm_num [vec] at h1)
  all_goals (try norm_num [vec] at h2)
  all_goals
    unfold OnLine
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Every max-plus segment in the tropical projective plane lies in a tropical line. -/
theorem segment_in_line (p q : Point) :
    ∃ a b : ℝ, ∀ z : Point, OnSegment p q z → OnLine a b z := by
  refine ⟨cross p q 0 - cross p q 1, cross p q 0 - cross p q 2, ?_⟩
  intro z hz
  obtain ⟨t, rfl⟩ := hz
  exact line_of_noUnique _ _ (noUnique_mix p q t)

theorem fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r)
    (p q : Point) (z : Fin 5 → Point) (hz : ∀ i, OnSegment p q (z i)) :
    h ≤ fitLoss h r s z := by
  obtain ⟨a, b, hab⟩ := segment_in_line p q
  have hline := line_lower (s := s) hh hr a b
  have h0 := residual_le_dist (p := sample h r s 0) (hab _ (hz 0))
  have h1 := residual_le_dist (p := sample h r s 1) (hab _ (hz 1))
  have h2 := residual_le_dist (p := sample h r s 2) (hab _ (hz 2))
  have h3 := residual_le_dist (p := sample h r s 3) (hab _ (hz 3))
  have h4 := residual_le_dist (p := sample h r s 4) (hab _ (hz 4))
  unfold lineLoss fitLoss total at *
  linarith

theorem centered_fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (p q : Point) (z : Fin 5 → Point) (hz : ∀ i, OnSegment p q (z i))
    (hc : OnSegment p q (center h)) : 2 * h ≤ fitLoss h r s z := by
  obtain ⟨a, b, hab⟩ := segment_in_line p q
  have hline := centered_line_lower hh hr hs (hab _ hc)
  have h0 := residual_le_dist (p := sample h r s 0) (hab _ (hz 0))
  have h1 := residual_le_dist (p := sample h r s 1) (hab _ (hz 1))
  have h2 := residual_le_dist (p := sample h r s 2) (hab _ (hz 2))
  have h3 := residual_le_dist (p := sample h r s 3) (hab _ (hz 3))
  have h4 := residual_le_dist (p := sample h r s 4) (hab _ (hz 4))
  unfold lineLoss fitLoss total at *
  linarith

end MedianObstruction
