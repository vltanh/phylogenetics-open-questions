import CherryTV.Laws

namespace CherryTV

lemma advance_sub (n d : ℝ) (p q : Mass) (k : ℕ) :
    advance n d (fun j => p j - q j) k = advance n d p k - advance n d q k := by
  cases k <;> simp [advance, birth, stay, shift] <;> ring

lemma advance_scale (n d a : ℝ) (p : Mass) (k : ℕ) :
    advance n d (fun j => a * p j) k = a * advance n d p k := by
  cases k <;> simp [advance, birth, stay, shift] <;> ring

lemma advance_gradient (n : ℝ) (hn : n ≠ 0) (hn2 : n + 2 ≠ 0)
    (p : Mass) (k : ℕ) :
    advance (n + 2) (n + 2) (fun j => shift p j - p j) k =
      n / (n + 2) * (shift (advance n n p) k - advance n n p k) := by
  rcases k with _ | k
  · simp [advance, birth, stay, shift]
    field_simp
    <;> ring
  · rcases k with _ | k
    · simp [advance, birth, stay, shift]
      field_simp
      <;> ring
    · simp [advance, birth, stay, shift, Nat.cast_add, Nat.cast_one]
      field_simp
      <;> ring

lemma yBound_pos (t : ℕ) : 0 < yBound t := by unfold yBound; positivity

lemma yBound_step (t : ℕ) :
    yBound t * (((t : ℝ) + 2) / (t + 4)) = yBound (t + 1) := by
  unfold yBound
  push_cast
  have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (t : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (t : ℝ) + 4 ≠ 0 := by positivity
  field_simp
  <;> ring

/-- An exact signed-distribution identity, at every order and every count. -/
theorem gradient_identity (t k : ℕ) :
    unrootY t k - rootY (t + 2) k =
      yBound t * (shift (rootY t) k - rootY t k) := by
  induction t generalizing k with
  | zero =>
    rcases k with _ | k
    · norm_num [unrootY, rootY, advance, birth, stay, shift, point, yBound]
    · rcases k with _ | k
      · norm_num [unrootY, rootY, advance, birth, stay, shift, point, yBound]
      · simp [unrootY, rootY, advance, birth, stay, shift, point, yBound]
        intro h
        subst k
        norm_num
  | succ t ih =>
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have h4 : ((t : ℝ) + 2) + 2 ≠ 0 := by positivity
    have ha : ((t : ℝ) + 2) + 2 = t + 4 := by ring
    have hf : (fun j => unrootY t j - rootY (t + 2) j) =
        (fun j => yBound t * (shift (rootY t) j - rootY t j)) := funext ih
    have hrec : unrootY (t + 1) k - rootY ((t + 1) + 2) k =
        advance (t + 4) (t + 4) (fun j => unrootY t j - rootY (t + 2) j) k := by
      rw [show (t + 1) + 2 = (t + 2) + 1 by omega, unrootY, rootY]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      rw [ha]
      exact (advance_sub _ _ _ _ _).symm
    rw [hrec, hf, advance_scale]
    have hc := advance_gradient ((t : ℝ) + 2) h2 h4 (rootY t) k
    rw [ha] at hc
    rw [hc, ← mul_assoc, yBound_step]
    rfl

/-- The exact distance can be evaluated using the rooted law two leaves smaller. -/
theorem exact_distance (t : ℕ) :
    yDistance t = yBound t / 2 *
      ∑ k ∈ Finset.range (t + 5), |shift (rootY t) k - rootY t k| := by
  unfold yDistance tv
  have he : ∀ k, |rootY (t + 2) k - unrootY t k| =
      yBound t * |shift (rootY t) k - rootY t k| := by
    intro k
    rw [abs_sub_comm, gradient_identity, abs_mul, abs_of_pos (yBound_pos t)]
  simp_rw [he]
  rw [← Finset.mul_sum]
  ring

theorem yule_upper_bound (t : ℕ) : yDistance t ≤ yBound t := by
  have hp := rootY_law t
  have hm : mass (t + 4) (rootY t) = 1 :=
    (mass_extend hp.2.1 (by omega)).trans hp.2.2
  have hms : mass (t + 4) (shift (rootY t)) = 1 := by
    rw [show t + 4 = (t + 3) + 1 by omega, mass_shift]
    exact (mass_extend hp.2.1 (by omega)).trans hp.2.2
  have hs : ∀ k, 0 ≤ shift (rootY t) k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact hp.1 k
  have hsum : (∑ k ∈ Finset.range (t + 5),
      |shift (rootY t) k - rootY t k|) ≤ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.range (t + 5), (shift (rootY t) k + rootY t k) := by
        apply Finset.sum_le_sum
        intro k _
        apply abs_le.mpr
        constructor <;> linarith [hs k, hp.1 k]
      _ = 2 := by
        rw [Finset.sum_add_distrib]
        change mass (t + 4) (shift (rootY t)) + mass (t + 4) (rootY t) = 2
        rw [hms, hm]; norm_num
  rw [exact_distance]
  calc
    _ ≤ yBound t / 2 * 2 := mul_le_mul_of_nonneg_left hsum (div_nonneg (yBound_pos t).le (by norm_num))
    _ = yBound t := by ring

end CherryTV
