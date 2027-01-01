module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

variable {q : ℕ} {M : Channel q}

private theorem draw_as_forest (M : Channel q) (xs : Level q) (f : Level q → ℝ) :
    draw M xs f = forest 1 M 1 xs f := by
  have h : offspring 1 xs = xs := List.flatMap_singleton' xs
  rw [forest, h]
  rfl

private theorem append_moments (hM : Stochastic M) (b n : ℕ) (j : Fin q) (xs : Level q)
    (f g h : Level q → ℝ) (hadd : ∀ u v, f (u ++ v) = g u + h v) :
    forest b M n (j :: xs) f = forest b M n [j] g + forest b M n xs h ∧
    forest b M n (j :: xs) (fun t => (f t)^2) =
      forest b M n [j] (fun t => (g t)^2) +
      forest b M n [j] g * (2 * forest b M n xs h) +
      forest b M n xs (fun t => (h t)^2) := by
  rw [show j :: xs = [j] ++ xs from rfl, forest_append hM, forest_append hM b n [j] xs]
  simp only [hadd, add_sq, forest_add, forest_const hM, forest_scale hM]
  have hcross (x : ℝ) : 2 * x * forest b M n xs h = (2 * forest b M n xs h) * x := by ring
  simp only [hcross, forest_scale hM, true_and]
  rw [mul_comm (2 * forest b M n xs h)]

private theorem weighted_affine (hM : Stochastic M) (i : Fin q) (x y : Vec q) (r s : ℝ) :
    (∑ j, M i j * (x j + y j * r + s)) =
    (∑ j, M i j * x j) + (∑ j, M i j * y j) * r + s := by
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hM.2, one_mul]

/-- Each additional child contributes its own second moment and the cross terms
with the preceding children. -/
private theorem replicate_moments (hM : Stochastic M) (b n : ℕ) (i : Fin q)
    (g : ℕ → Level q → ℝ) (hzero : g 0 [] = 0)
    (hadd : ∀ k u v, g (k+1) (u ++ v) = g 1 u + g k v) (k : ℕ) :
    let μ := ∑ j, M i j * forest b M n [j] (g 1)
    let ν := ∑ j, M i j * forest b M n [j] (fun t => (g 1 t)^2)
    draw M (List.replicate k i) (fun xs => forest b M n xs (g k)) = k * μ ∧
    draw M (List.replicate k i) (fun xs => forest b M n xs (fun t => (g k t)^2)) =
      k * ν + (k : ℝ) * (k - 1) * μ^2 := by
  intro μ ν
  induction k with
  | zero => simp [draw, hzero]
  | succ k ih =>
    have h (j : Fin q) (xs : Level q) :=
      append_moments hM b n j xs (g (k+1)) (g 1) (g k) (hadd k)
    rw [List.replicate_succ, draw, draw]
    simp only [draw_as_forest] at ih
    constructor
    · simp only [fun j xs => (h j xs).1, draw_as_forest, forest_add, forest_const hM, ih.1]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hM.2, one_mul,
        Nat.cast_add, Nat.cast_one]
      change μ + k * μ = _
      ring
    · simp only [fun j xs => (h j xs).2, draw_as_forest, forest_add, forest_const hM,
        forest_scale hM, ih.1, ih.2]
      rw [weighted_affine hM]
      change ν + μ * _ + _ = _
      push_cast
      ring

/-- For the combined level `t` of `k` subtrees, the sum of the centered shares is
`share b n a t - k * z`. When `k = b`, their average is the next centered share. -/
private theorem child_moments (hM : Stochastic M) {b : ℕ} (hb : 0 < b)
    (a : Fin q) (z : ℝ) (n : ℕ) (i : Fin q) :
    let μ := ∑ j, M i j * forest b M n [j] (fun t => share b n a t - z)
    forest b M (n+1) [i] (fun t => share b (n+1) a t - z) = μ ∧
    (b : ℝ) * moment b M a z (n+1) i =
      (∑ j, M i j * moment b M a z n j) + ((b : ℝ) - 1) * μ^2 := by
  let g (k : ℕ) (t : Level q) := share b n a t - (k : ℝ) * z
  have hzero : g 0 [] = 0 := by simp [g, share, counts]
  have hadd (k : ℕ) (u v : Level q) : g (k+1) (u ++ v) = g 1 u + g k v := by
    simp only [g, share, counts_append, Pi.add_apply, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hb' : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have hscale : g b = fun t => (b : ℝ) * (share b (n+1) a t - z) := by
    funext t
    unfold g share
    rw [pow_succ, div_mul_eq_div_div, mul_sub, mul_div_cancel₀ _ hb']
  have h1 : g 1 = fun t => share b n a t - z := by simp [g]
  have h := replicate_moments hM b n i g hzero hadd b
  have hchildren : offspring b [i] = List.replicate b i := by simp [offspring]
  dsimp only at h
  rw [← hchildren, ← forest, ← forest] at h
  simp only [h1, hscale, mul_pow, forest_scale hM] at h
  refine ⟨mul_left_cancel₀ hb' h.1, mul_left_cancel₀ hb' ?_⟩
  rw [← mul_assoc, ← pow_two, mul_add, ← mul_assoc]
  exact h.2

theorem branch_moments {q b : ℕ} {M : Channel q} (hM : Stochastic M) (hb : 2 ≤ b)
    (a : Fin q) (z : ℝ) (n : ℕ) (i : Fin q) :
    forest b M n [i] (share b n a) = (M ^ n) i a ∧
    (b:ℝ) * moment b M a z (n+1) i =
      (∑ j, M i j * moment b M a z n j) +
      ((b:ℝ)-1) * ((M ^ (n+1)) i a - z)^2 := by
  have hb' : 0 < b := by omega
  have hmean (r : ℕ) (j : Fin q) :
      forest b M r [j] (share b r a) = (M ^ r) j a := by
    induction r generalizing j with
    | zero => simp [forest, share, counts, List.count_singleton, Matrix.one_apply]
    | succ r ih =>
      have h := (child_moments hM hb' a 0 r j).1
      simp only [sub_zero, ih] at h
      rw [pow_succ', Matrix.mul_apply]
      exact h
  refine ⟨hmean n i, ?_⟩
  obtain ⟨hfirst, hsecond⟩ := child_moments hM hb' a z n i
  rw [← hfirst, forest_sub, forest_const hM, hmean] at hsecond
  exact hsecond

end CriticalCensus
