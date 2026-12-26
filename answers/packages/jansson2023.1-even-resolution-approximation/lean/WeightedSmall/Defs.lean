import Mathlib

/-! Concrete attachment templates and weighted triplet objectives.
    These definitions are copied verbatim into the independent Challenge. -/
namespace WeightedSmall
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

end WeightedSmall
