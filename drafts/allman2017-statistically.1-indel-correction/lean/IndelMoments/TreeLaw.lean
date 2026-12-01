module
public import IndelMoments.Defs
public import IndelMoments.Channel

@[expose] public section

namespace IndelMoments.Tree

noncomputable section

/- A finite law represented without combining repeated outcomes. -/
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

theorem mean_congr {α : Type*} (μ : Law α) {f g : α → ℝ}
    (h : ∀ x, f x = g x) : mean μ f = mean μ g := by
  induction μ with
  | nil => rfl
  | cons a rest ih => simp only [mean, h, ih]

theorem mean_zero {α : Type*} (μ : Law α) : mean μ (fun _ => 0) = 0 := by
  induction μ with
  | nil => rfl
  | cons a rest ih => simp only [mean, mul_zero, ih, add_zero]

theorem mean_add {α : Type*} (μ : Law α) (f g : α → ℝ) :
    mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  induction μ with
  | nil => simp [mean]
  | cons a rest ih => simp only [mean, ih]; ring

theorem mean_mul_const {α : Type*} (μ : Law α) (f : α → ℝ) (c : ℝ) :
    mean μ (fun x => f x * c) = mean μ f * c := by
  induction μ with
  | nil => simp [mean]
  | cons a rest ih => simp only [mean, ih]; ring

theorem mean_const_mul {α : Type*} (μ : Law α) (f : α → ℝ) (c : ℝ) :
    mean μ (fun x => c * f x) = c * mean μ f := by
  simpa only [mul_comm] using mean_mul_const μ f c

theorem mean_neg {α : Type*} (μ : Law α) (f : α → ℝ) :
    mean μ (fun x => -f x) = -mean μ f := by
  simpa using mean_const_mul μ f (-1)

theorem mean_sub {α : Type*} (μ : Law α) (f g : α → ℝ) :
    mean μ (fun x => f x - g x) = mean μ f - mean μ g := by
  simp only [sub_eq_add_neg, mean_add, mean_neg]

theorem mean_div {α : Type*} (μ : Law α) (f : α → ℝ) (c : ℝ) :
    mean μ (fun x => f x / c) = mean μ f / c := by
  simpa only [div_eq_mul_inv] using mean_mul_const μ f c⁻¹

theorem mean_append {α : Type*} (μ ν : Law α) (f : α → ℝ) :
    mean (μ ++ ν) f = mean μ f + mean ν f := by
  induction μ with
  | nil => simp [mean]
  | cons a rest ih => simp [mean, ih, add_assoc]

theorem mean_scale {α : Type*} (w : ℝ) (μ : Law α) (f : α → ℝ) :
    mean (scale w μ) f = w * mean μ f := by
  induction μ with
  | nil => simp [scale, mean]
  | cons a rest ih =>
      change (w*a.1)*f a.2+mean (scale w rest) f=w*(a.1*f a.2+mean rest f)
      rw [ih]
      ring

theorem mean_bind {α β : Type*} (μ : Law α) (f : α → Law β) (g : β → ℝ) :
    mean (bind μ f) g = mean μ (fun x => mean (f x) g) := by
  induction μ with
  | nil => rfl
  | cons a rest ih =>
      simp only [bind, mean_append, mean_scale, ih, mean]

theorem mean_point {α : Type*} (x : α) (f : α → ℝ) :
    mean (point x) f = f x := by simp [point, mean]

theorem mean_mapped {α β : Type*} (μ : Law α) (f : α → β) (g : β → ℝ) :
    mean (mapped μ f) g = mean μ (fun x => g (f x)) := by
  simp only [mapped, mean_bind, mean_point]

theorem mean_const {α : Type*} (μ : Law α)
    (hμ : mean μ (fun _ => 1) = 1) (c : ℝ) : mean μ (fun _ => c) = c := by
  simpa [hμ] using mean_const_mul μ (fun _ => 1) c

theorem mean_bernoulli (p : ℝ) (f : Bool → ℝ) :
    mean (bernoulliLaw p) f = p * f true + (1 - p) * f false := by
  simp [bernoulliLaw, mean]

theorem point_valid {α : Type*} (x : α) : Valid (point x) := by
  constructor
  · exact mean_point x _
  · simp [point]

theorem bernoulli_valid (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    Valid (bernoulliLaw p) := by
  constructor
  · simp [bernoulliLaw, mean] <;> ring
  · intro a ha
    simp only [bernoulliLaw, List.mem_cons, List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact hp
    · exact sub_nonneg.mpr hp₁

theorem weights_bind_nonneg {α β : Type*} (μ : Law α) (f : α → Law β)
    (hμ : ∀ a ∈ μ, 0 ≤ a.1) (hf : ∀ x a, a ∈ f x → 0 ≤ a.1) :
    ∀ a ∈ bind μ f, 0 ≤ a.1 := by
  revert hμ
  induction μ with
  | nil => intro hμ; simp [bind]
  | cons a rest ih =>
      intro hμ
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        exact mul_nonneg (hμ a (by simp)) (hf a.2 c hc)
      · exact ih (fun c hc => hμ c (by simp [hc])) b hb

theorem bind_valid {α β : Type*} (μ : Law α) (f : α → Law β)
    (hμ : Valid μ) (hf : ∀ x, Valid (f x)) : Valid (bind μ f) := by
  constructor
  · rw [mean_bind]
    have he : ∀ x, mean (f x) (fun _ => 1) = 1 := fun x => (hf x).1
    rw [mean_congr μ he]
    exact hμ.1
  · exact weights_bind_nonneg μ f hμ.2 (fun x => (hf x).2)

theorem mean_swap {α β : Type*} (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    mean μ (fun x => mean ν (f x)) = mean ν (fun y => mean μ (fun x => f x y)) := by
  induction μ with
  | nil =>
      simpa only [mean] using (mean_zero ν).symm
  | cons a rest ih =>
      simp only [mean, mean_add, mean_const_mul, ih]

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

/- Literal emitted chunk: an insertion precedes an independently retained original. -/
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

/- The actual finite sequence channel, concatenating independent site outputs. -/
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

theorem site_valid (θ : Parameters) (hθ : θ.Valid) (x : Bool) : Valid (siteLaw θ x) := by
  rcases hθ with ⟨hp, hp₁, hr, hr₁, hu, hu₁⟩
  apply bind_valid _ _ (bernoulli_valid _ hp hp₁)
  intro d
  apply bind_valid _ _ (bernoulli_valid _ hu hu₁)
  intro b
  apply bind_valid _ _ (bernoulli_valid _ (by linarith) (by linarith))
  intro e
  apply bind_valid _ _ (bernoulli_valid _ (by norm_num) (by norm_num))
  intro z
  exact point_valid _

theorem channel_valid (θ : Parameters) (hθ : θ.Valid) (x : List Bool) :
    Valid (channel θ x) := by
  induction x with
  | nil => exact point_valid _
  | cons x xs ih =>
      apply bind_valid _ _ (site_valid θ hθ x)
      intro a
      exact bind_valid _ _ ih (fun _ => point_valid _)

theorem uniform_valid (m : ℕ) : Valid (uniformString m) := by
  induction m with
  | zero => exact point_valid _
  | succ m ih =>
      apply bind_valid _ _ (bernoulli_valid _ (by norm_num) (by norm_num))
      intro x
      exact bind_valid _ _ ih (fun _ => point_valid _)

theorem along_valid (path : List Parameters)
    (hpath : ∀ θ ∈ path, θ.Valid) (x : List Bool) : Valid (along path x) := by
  revert x
  revert hpath
  induction path with
  | nil => intro hpath x; exact point_valid _
  | cons θ rest ih =>
      intro hpath x
      apply bind_valid _ _ (channel_valid θ (hpath θ (by simp)) x)
      intro y
      exact ih (fun η hη => hpath η (by simp [hη])) y

end

end IndelMoments.Tree
