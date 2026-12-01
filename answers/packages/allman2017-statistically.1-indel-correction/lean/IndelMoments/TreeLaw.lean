import IndelMoments.Channel

namespace IndelMoments.Tree

noncomputable section

/-- A finite law represented without combining repeated outcomes. -/
abbrev Law (α : Type*) := List (ℝ × α)

def mean {α : Type*} : Law α → (α → ℝ) → ℝ
  | [], _ => 0
  | a :: rest, f => a.1 * f a.2 + mean rest f

def point {α : Type*} (x : α) : Law α := [(1, x)]

def scale {α : Type*} (w : ℝ) (μ : Law α) : Law α :=
  μ.map fun a => (w * a.1, a.2)

def bind {α β : Type*} : Law α → (α → Law β) → Law β
  | [], _ => []
  | a :: rest, f => scale a.1 (f a.2) ++ bind rest f

def mapped {α β : Type*} (μ : Law α) (f : α → β) : Law β :=
  bind μ fun x => point (f x)

def bernoulliLaw (p : ℝ) : Law Bool := [(p, true), (1 - p, false)]

def Valid {α : Type*} (μ : Law α) : Prop :=
  mean μ (fun _ => 1) = 1 ∧ ∀ a ∈ μ, 0 ≤ a.1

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
  | cons a rest ih => simp [scale, mean, ih, mul_add, mul_assoc]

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
    simp only [bernoulliLaw, List.mem_cons, List.mem_singleton] at ha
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
      induction ν with
      | nil => rfl
      | cons a rest ih => simp [mean, ih]
  | cons a rest ih =>
      simp only [mean, mean_add, mean_const_mul, ih]

structure Parameters where
  survival : ℝ
  correlation : ℝ
  insertion : ℝ

def Parameters.Valid (θ : Parameters) : Prop :=
  0 ≤ θ.survival ∧ θ.survival ≤ 1 ∧
    0 ≤ θ.correlation ∧ θ.correlation ≤ 1 ∧
    0 ≤ θ.insertion ∧ θ.insertion ≤ 1

def growth (θ : Parameters) : ℝ := θ.survival + θ.insertion
def attenuation (θ : Parameters) : ℝ := θ.survival * θ.correlation
def offspringVariance (θ : Parameters) : ℝ :=
  θ.survival * (1 - θ.survival) + θ.insertion * (1 - θ.insertion)

/-- Literal emitted chunk: an insertion precedes an independently retained original. -/
def siteLaw (θ : Parameters) (x : Bool) : Law (List Bool) :=
  bind (bernoulliLaw θ.survival) fun d =>
    bind (bernoulliLaw θ.insertion) fun b =>
      bind (bernoulliLaw ((1 + θ.correlation) / 2)) fun e =>
        mapped (bernoulliLaw (1 / 2)) fun z =>
          (if b then [z] else []) ++ (if d then [x == e] else [])

/-- The actual finite sequence channel, concatenating independent site outputs. -/
def channel (θ : Parameters) : List Bool → Law (List Bool)
  | [] => point []
  | x :: xs => bind (siteLaw θ x) fun a =>
      mapped (channel θ xs) fun b => a ++ b

def uniformString : ℕ → Law (List Bool)
  | 0 => point []
  | n + 1 => bind (bernoulliLaw (1 / 2)) fun x =>
      mapped (uniformString n) fun xs => x :: xs

def along : List Parameters → List Bool → Law (List Bool)
  | [], x => point x
  | θ :: rest, x => bind (channel θ x) (along rest)

def lengthStat (x : List Bool) : ℝ := x.length
def signStat (x : List Bool) : ℝ := (x.map IndelMoments.sign).sum
def pairStat (x : List Bool) : ℝ := (signStat x ^ 2 - lengthStat x) / 2
def mixedStat (x : List Bool) : ℝ := lengthStat x * signStat x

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
