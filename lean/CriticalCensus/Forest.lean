module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

variable {q : ℕ} {M : Channel q} {b n : ℕ} {x : Level q}

@[simp] theorem offspring_length (b : ℕ) (xs : Level q) :
    (offspring b xs).length = b * xs.length := by
  induction xs with
  | nil => simp [offspring]
  | cons i t ih =>
    simp only [offspring] at *
    simp [ih, Nat.mul_succ, add_comm]

private theorem draw_mono (hM : Stochastic M) (xs : Level q) {f g : Level q → ℝ}
    (h : ∀ t, t.length = xs.length → f t ≤ g t) :
    draw M xs f ≤ draw M xs g := by
  induction xs generalizing f g with
  | nil => exact h [] rfl
  | cons i t ih =>
    rw [draw, draw]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (ih fun l hl => h (j :: l) (by simp [hl])) (hM.1 i j)

theorem forest_mono (hM : Stochastic M) (b n : ℕ) (xs : Level q) {f g : Level q → ℝ}
    (h : ∀ t, t.length = b ^ n * xs.length → f t ≤ g t) :
    forest b M n xs f ≤ forest b M n xs g := by
  induction n generalizing xs with
  | zero => exact h xs (by simp)
  | succ n ih =>
    rw [forest, forest]
    refine draw_mono hM _ fun t ht => ih t ?_
    exact fun u hu => h u (by rw [hu, ht, offspring_length, pow_succ, mul_assoc])

private theorem draw_const (hM : Stochastic M) (xs : Level q) (c : ℝ) :
    draw M xs (fun _ => c) = c := by
  induction xs with
  | nil => rfl
  | cons i t ih => rw [draw]; simp only [ih, ← Finset.sum_mul, hM.2, one_mul]

theorem forest_const {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ) (xs : Level q) (c : ℝ) :
    forest b M n xs (fun _ => c) = c := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp only [forest, ih, draw_const hM]

private theorem draw_lin (M : Channel q) (xs : Level q) (a : ℝ) (f g : Level q → ℝ) :
    draw M xs (fun t => a * f t + g t) = a * draw M xs f + draw M xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons i t ih =>
    rw [draw, draw, draw, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih (fun u => f (j::u)) (fun u => g (j::u))]; ring

theorem forest_lin (b : ℕ) (M : Channel q) (n : ℕ) (xs : Level q)
    (a : ℝ) (f g : Level q → ℝ) :
    forest b M n xs (fun t => a * f t + g t) =
      a * forest b M n xs f + forest b M n xs g := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [forest, ih]
    exact draw_lin M _ _ _ _

theorem forest_add (b : ℕ) (M : Channel q) (n : ℕ) (xs : Level q) (f g : Level q → ℝ) :
    forest b M n xs (fun t => f t + g t) =
      forest b M n xs f + forest b M n xs g := by
  simpa only [one_mul] using forest_lin b M n xs 1 f g

theorem forest_scale (hM : Stochastic M) (b n : ℕ) (xs : Level q)
    (a : ℝ) (f : Level q → ℝ) :
    forest b M n xs (fun t => a * f t) = a * forest b M n xs f := by
  simpa only [forest_const hM, add_zero] using forest_lin b M n xs a f (fun _ => 0)

theorem forest_sub (b : ℕ) (M : Channel q) (n : ℕ) (xs : Level q) (f g : Level q → ℝ) :
    forest b M n xs (fun t => f t - g t) =
      forest b M n xs f - forest b M n xs g := by
  simpa only [neg_one_mul, sub_eq_neg_add] using forest_lin b M n xs (-1) g f

theorem forest_box (hM : Stochastic M) (b n : ℕ) (xs : Level q)
    {f : Level q → ℝ} (hf : box f) :
    0 ≤ forest b M n xs f ∧ forest b M n xs f ≤ 1 := by
  constructor
  · rw [← forest_const hM b n xs 0]
    exact forest_mono hM b n xs fun t _ => (hf t).1
  · rw [← forest_const hM b n xs 1]
    exact forest_mono hM b n xs fun t _ => (hf t).2

theorem forest_split {q : ℕ} (b : ℕ) (M : Channel q) (n k : ℕ) (xs : Level q) (f : Level q → ℝ) :
    forest b M (n+k) xs f = forest b M n xs (fun t => forest b M k t f) := by
  induction n generalizing xs with
  | zero => rw [zero_add, forest]
  | succ n ih => simp only [Nat.succ_add, forest, ih]

@[simp] theorem counts_append {q : ℕ} (xs ys : Level q) :
    counts (xs ++ ys) = counts xs + counts ys := by
  ext i
  simp [counts]

@[simp] theorem forest_nil (b : ℕ) (M : Channel q) (n : ℕ) (f : Level q → ℝ) :
    forest b M n [] f = f [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [forest, offspring, draw, ih]

theorem forest_sum (hM : Stochastic M) (b n : ℕ) (xs : Level q)
    {α : Type} (s : Finset α) (f : α → Level q → ℝ) :
    forest b M n xs (fun t => ∑ i ∈ s, f i t) =
      ∑ i ∈ s, forest b M n xs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [forest_const hM]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, forest_add, ih]

private theorem draw_append (M : Channel q) (xs ys : Level q) (f : Level q → ℝ) :
    draw M (xs ++ ys) f = draw M xs (fun u => draw M ys (fun v => f (u ++ v))) := by
  induction xs generalizing f with
  | nil => simp [draw]
  | cons i t ih => simp only [List.cons_append, draw, ih]

private theorem draw_forest (hM : Stochastic M) (b n : ℕ) (xs ys : Level q)
    (f : Level q → Level q → ℝ) :
    draw M ys (fun v => forest b M n xs (fun u => f u v)) =
      forest b M n xs (fun u => draw M ys (f u)) := by
  induction ys generalizing f with
  | nil => rfl
  | cons i t ih =>
    rw [draw]
    simp only [draw, forest_sum hM, forest_scale hM]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (M i j * ·) (ih (fun u v => f u (j :: v)))

theorem forest_append {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ) (xs ys : Level q)
    (f : Level q → ℝ) :
    forest b M n (xs ++ ys) f =
      forest b M n xs (fun u => forest b M n ys (fun v => f (u ++ v))) := by
  induction n generalizing xs ys f with
  | zero => rfl
  | succ n ih =>
    have e : offspring b (xs ++ ys) = offspring b xs ++ offspring b ys := by
      simp [offspring]
    rw [forest, e, draw_append, forest]
    apply congrArg (draw M (offspring b xs))
    funext x
    simp only [ih, forest, draw_forest hM]

theorem law_box {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ) (i : Fin q) {f : Counts q → ℝ}
    (hf : box f) : 0 ≤ law b M n i f ∧ law b M n i f ≤ 1 := by
  exact forest_box hM b n [i] (f := fun t => f (counts t)) fun t => hf (counts t)

theorem le_distance (hM : Stochastic M) (b n : ℕ) (i j : Fin q)
    {f : Counts q → ℝ} (hf : box f) :
    |law b M n i f - law b M n j f| ≤ distance b M n i j := by
  apply le_csSup _ (show _ ∈ {z : ℝ | ∃ g, box g ∧ z = |law b M n i g - law b M n j g|}
    from ⟨f, hf, rfl⟩)
  refine ⟨1, ?_⟩
  rintro z ⟨g, hg, rfl⟩
  rcases law_box hM b n i hg with ⟨hi, hi'⟩
  rcases law_box hM b n j hg with ⟨hj, hj'⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem distance_le {i j : Fin q} {d : ℝ}
    (h : ∀ f, box f → |law b M n i f - law b M n j f| ≤ d) :
    distance b M n i j ≤ d := by
  unfold distance
  apply csSup_le
  · exact ⟨_, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rintro z ⟨f, hf, rfl⟩
    exact h f hf

end CriticalCensus
