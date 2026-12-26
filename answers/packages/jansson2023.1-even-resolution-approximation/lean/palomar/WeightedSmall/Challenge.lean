import Mathlib

namespace WeightedSmallChallenge
open scoped BigOperators

def baseDisplays (a b c : ℕ) : Prop :=
  (a = b ∧ a ≠ c) ∨ (a ≠ b ∧ c < a ∧ c < b)

instance (a b c : ℕ) : Decidable (baseDisplays a b c) :=
  inferInstanceAs (Decidable ((a = b ∧ a ≠ c) ∨ (a ≠ b ∧ c < a ∧ c < b)))

noncomputable def baseKernel (a b c : ℕ) : ℝ :=
  if baseDisplays a b c then 1 else 0

abbrev EvenSlot (h : ℕ) := Fin h ⊕ Bool

def macroIndex {h : ℕ} : EvenSlot h → ℕ
  | .inl i => i.val
  | .inr _ => h

noncomputable def evenKernel {h : ℕ} (a b c : EvenSlot h) : ℝ :=
  baseKernel (macroIndex a) (macroIndex b) (macroIndex c) +
    if a = .inr true ∧ b = .inr true ∧ c = .inr false then 1 else 0

noncomputable def mean {σ : Type*} [Fintype σ]
    (p : σ → ℝ) (K : σ → σ → σ → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, p a * p b * p c * K a b c

noncomputable def evenMass (h : ℕ) (c a b : ℝ) : EvenSlot h → ℝ
  | .inl _ => c
  | .inr false => a
  | .inr true => b

noncomputable def denominator (h : ℕ) : ℝ := h * Real.sqrt 5 + 3
noncomputable def evenRatio (h : ℕ) : ℝ := (1 - 5 / denominator h ^ 2) / 3
noncomputable def oddRatio (k : ℕ) : ℝ := (1 - 1 / (k : ℝ)^2) / 3
noncomputable def optimalEvenMass (h : ℕ) : EvenSlot h → ℝ :=
  evenMass h (Real.sqrt 5 / denominator h) (1 / denominator h)
    (2 / denominator h)

structure Triplet (α : Type*) where
  left : α
  right : α
  out : α
  left_ne_right : left ≠ right
  left_ne_out : left ≠ out
  right_ne_out : right ≠ out

def StochasticRows {α σ : Type*} [Fintype σ] (d : α → σ → ℝ) : Prop :=
  (∀ x s, 0 ≤ d x s) ∧ ∀ x, ∑ s, d x s = 1

noncomputable def dirac {σ : Type*} [DecidableEq σ] (s t : σ) : ℝ :=
  if t = s then 1 else 0

noncomputable def localMean {α σ : Type*} [Fintype σ]
    (K : σ → σ → σ → ℝ) (d : α → σ → ℝ) (r : Triplet α) : ℝ :=
  ∑ a, ∑ b, ∑ c, d r.left a * d r.right b * d r.out c * K a b c

noncomputable def potential {α σ ι : Type*} [Fintype σ] [Fintype ι]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (d : α → σ → ℝ) : ℝ := ∑ i, w i * localMean K d (rows i)

noncomputable def score {α σ ι : Type*} [Fintype ι]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (f : α → σ) : ℝ :=
  ∑ i, w i * K (f (rows i).left) (f (rows i).right) (f (rows i).out)

noncomputable def bucket {α : Type*} [Fintype α] (f : α → ℕ) (i : ℕ) : Finset α :=
  Finset.univ.filter (fun x => f x = i)

noncomputable def suffix {α : Type*} [Fintype α] (f : α → ℕ) (i : ℕ) : Finset α :=
  Finset.univ.filter (fun x => i ≤ f x)

noncomputable def baseClusters {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : Finset (Finset α) :=
  (Finset.range k).image (bucket f) ∪
    (Finset.range (k - 1)).image (suffix f)

def Laminar {α : Type*} (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def clusterDisplays {α : Type*} (H : Finset (Finset α)) (r : Triplet α) : Prop :=
  ∃ C ∈ H, r.left ∈ C ∧ r.right ∈ C ∧ r.out ∉ C

noncomputable def clusterScore {α ι : Type*} [Fintype ι]
    (H : Finset (Finset α)) (rows : ι → Triplet α) (w : ι → ℝ) : ℝ := by
  classical
  exact ∑ i,w i*(if clusterDisplays H (rows i) then 1 else 0)

noncomputable def evenClusters {α : Type*} [Fintype α] [DecidableEq α] {h : ℕ}
    (f : α → EvenSlot h) : Finset (Finset α) :=
  insert (Finset.univ.filter (fun x => f x = .inr true))
    (baseClusters (h + 1) (macroIndex ∘ f))

theorem base_cyclic (a b c : ℕ) :
    baseKernel a b c + baseKernel b c a + baseKernel c a b =
      if a = b ∧ b = c then 0 else 1 := by
  sorry

theorem base_moment {k : ℕ} (p : Fin k → ℝ) :
    3 * mean p (fun a b c => baseKernel a.val b.val c.val) =
      (∑ i, p i)^3 - ∑ i, (p i)^3 := by
  sorry

theorem odd_moment {k : ℕ} (hk : 0 < k) :
    mean (fun _ : Fin k => (1 : ℝ) / k)
      (fun a b c => baseKernel a.val b.val c.val) = oddRatio k := by
  sorry

theorem even_moment (h : ℕ) (c a b : ℝ) (hsum : h*c+a+b=1) :
    3 * mean (evenMass h c a b) evenKernel =
      1 - h*c^3 - (a+b)^3 + 3*a*b^2 := by
  sorry

theorem optimal_even_stochastic (h : ℕ) :
    (∀ s, 0 ≤ optimalEvenMass h s) ∧ ∑ s, optimalEvenMass h s = 1 := by
  sorry

theorem optimal_even_moment (h : ℕ) :
    mean (optimalEvenMass h) evenKernel = evenRatio h := by
  sorry

theorem even_strict_improvement (h : ℕ) : oddRatio (h+1) < evenRatio h := by
  sorry

theorem two_node_ratio : evenRatio 0 = 4/27 := by
  sorry

theorem potential_update_average {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq α] [DecidableEq σ] (K : σ → σ → σ → ℝ)
    (rows : ι → Triplet α) (w : ι → ℝ) (d : α → σ → ℝ)
    (hd : StochasticRows d) (x : α) :
    (∑ s, d x s * potential K rows w (Function.update d x (dirac s))) =
      potential K rows w d := by
  sorry

theorem coordinate_step {α σ ι : Type*} [Fintype σ] [Fintype ι]
    [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (d : α → σ → ℝ) (hd : StochasticRows d) (x : α) :
    ∃ s, potential K rows w d ≤
      potential K rows w (Function.update d x (dirac s)) := by
  sorry

theorem weighted_completion {α σ ι : Type*} [Fintype α] [Fintype σ]
    [Fintype ι] [Nonempty σ] [DecidableEq α] [DecidableEq σ]
    (K : σ → σ → σ → ℝ) (rows : ι → Triplet α) (w : ι → ℝ)
    (p : σ → ℝ) (hp : ∀ s,0 ≤ p s) (hs : ∑ s,p s=1) :
    ∃ f : α → σ, mean p K * (∑ i,w i) ≤ score K rows w f := by
  sorry

theorem base_budget {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : (baseClusters k f).card ≤ k+(k-1) := by
  sorry

theorem base_laminar {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : Laminar (baseClusters k f) := by
  sorry

theorem base_display_iff {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) (hf : ∀ x,f x<k) (r : Triplet α) :
    clusterDisplays (baseClusters k f) r ↔
      baseDisplays (f r.left) (f r.right) (f r.out) := by
  sorry

theorem base_full {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (hk : 0<k) (f : α → ℕ) (hf : ∀ x,f x<k) :
    Finset.univ ∈ baseClusters k f := by
  sorry

theorem even_budget {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) : (evenClusters f).card ≤ 2*h+2 := by
  sorry

theorem even_laminar {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) : Laminar (evenClusters f) := by
  sorry

theorem even_display_iff {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) (r : Triplet α) :
    clusterDisplays (evenClusters f) r ↔
      evenKernel (f r.left) (f r.right) (f r.out)=1 := by
  sorry

theorem even_hierarchy_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (h : ℕ) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ H : Finset (Finset α), Finset.univ ∈ H ∧ Laminar H ∧ H.card ≤ 2*h+2 ∧
      evenRatio h*(∑ i,w i) ≤ clusterScore H rows w := by
  sorry

theorem odd_hierarchy_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (k : ℕ) (hk : 0<k) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ H : Finset (Finset α), Finset.univ ∈ H ∧ Laminar H ∧ H.card ≤ 2*k-1 ∧
      oddRatio k*(∑ i,w i) ≤ clusterScore H rows w := by
  sorry

end WeightedSmallChallenge
