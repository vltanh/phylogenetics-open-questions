import HeterogeneousBootstrap.Main

/-! Literal target copies using the complete library proof sources. Uncompiled draft. -/

noncomputable section
attribute [local instance] Classical.dec
open scoped BigOperators

namespace HeterogeneousBootstrapChallenge

def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def profile {α β : Type*} [Fintype α]
    (p : α → ℝ) (K : α → β → ℝ) (b : β) : ℝ :=
  ∑ a, p a * K a b

def tensor {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : (i : ι) → α i → ℝ) (x : (i : ι) → α i) : ℝ :=
  ∏ i, p i (x i)

def assembled {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {β : Type*}
    (p : (i : ι) → α i → ℝ)
    (S : ((i : ι) → α i) → β → ℝ) (b : β) : ℝ :=
  ∑ x, tensor p x * S x b

def direct {ι : Type*} [Fintype ι] {α τ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (τ i)] {β : Type*}
    (p : (i : ι) → α i → ℝ)
    (K : (i : ι) → α i → τ i → ℝ)
    (S : ((i : ι) → τ i) → β → ℝ) (b : β) : ℝ :=
  ∑ x, tensor p x * (∑ t, (∏ i, K i (x i) (t i)) * S t b)

def expectation {α : Type*} [Fintype α] (p h : α → ℝ) : ℝ :=
  ∑ a, p a * h a

def overlap {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, min (p a) (q a)

def tv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  1 - overlap p q

def BoundedTest {α : Type*} (h : α → ℝ) : Prop :=
  ∀ a, 0 ≤ h a ∧ h a ≤ 1

def radius {ι : Type*} [Fintype ι] (ε : ι → ℝ) : ℝ :=
  1 - ∏ i, (1 - ε i)

def bernoulli (d : ℝ) (b : Bool) : ℝ :=
  if b then d else 1 - d

def offZero {ι : Type*} (x : ι → Bool) : ℝ := by
  classical
  exact if x = (fun _ => false) then 0 else 1

/-- Proposition 1: profile normalization. -/
theorem profile_isLaw {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (K : α → β → ℝ)
    (hp : IsLaw p) (hK : ∀ a, IsLaw (K a)) : IsLaw (profile p K) := by
  exact HeterogeneousBootstrap.profile_isLaw p K hp hK

/-- Proposition 1: product normalization. -/
theorem tensor_isLaw {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : (i : ι) → α i → ℝ)
    (hp : ∀ i, IsLaw (p i)) : IsLaw (tensor p) := by
  exact HeterogeneousBootstrap.tensor_isLaw p hp

/-- Proposition 1: output normalization. -/
theorem assembled_isLaw {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {β : Type*} [Fintype β]
    (p : (i : ι) → α i → ℝ)
    (S : ((i : ι) → α i) → β → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hS : ∀ x, IsLaw (S x)) :
    IsLaw (assembled p S) := by
  exact HeterogeneousBootstrap.assembled_isLaw p S hp hS

/-- Proposition 1: exact composition. -/
theorem direct_eq_assembled {ι : Type*} [Fintype ι] {α τ : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (τ i)] {β : Type*}
    (p : (i : ι) → α i → ℝ)
    (K : (i : ι) → α i → τ i → ℝ)
    (S : ((i : ι) → τ i) → β → ℝ) (b : β) :
    direct p K S b = assembled (fun i => profile (p i) (K i)) S b := by
  exact HeterogeneousBootstrap.direct_eq_assembled p K S b

/-- Lemma 2: range. -/
theorem tv_bounds {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : IsLaw p) (hq : IsLaw q) : 0 ≤ tv p q ∧ tv p q ≤ 1 := by
  exact HeterogeneousBootstrap.tv_bounds p q hp hq

/-- Lemma 2: half-L1 identity. -/
theorem tv_eq_half_l1 {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
    tv p q = (∑ a, |p a - q a|) / 2 := by
  exact HeterogeneousBootstrap.tv_eq_half_l1 p q hp hq

/-- Lemma 2: bounded tests. -/
theorem test_gap_le_tv {α : Type*} [Fintype α]
    (p q h : α → ℝ) (hp : IsLaw p) (hq : IsLaw q) (hh : BoundedTest h) :
    |expectation p h - expectation q h| ≤ tv p q := by
  exact HeterogeneousBootstrap.test_gap_le_tv p q h hp hq hh

/-- Theorem 3: product overlap. -/
theorem tensor_overlap_lower {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i)) :
    (∏ i, overlap (p i) (q i)) ≤ overlap (tensor p) (tensor q) := by
  exact HeterogeneousBootstrap.tensor_overlap_lower p q hp hq

/-- Theorem 3: support sensitivity. -/
theorem product_sensitivity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (h : ((i : ι) → α i) → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i))
    (hh : BoundedTest h) :
    |expectation (tensor p) h - expectation (tensor q) h| ≤
      radius (fun i => tv (p i) (q i)) := by
  exact HeterogeneousBootstrap.product_sensitivity p q h hp hq hh

/-- Corollary 4: supplied radii. -/
theorem radius_sensitivity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (h : ((i : ι) → α i) → ℝ) (ε : ι → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i))
    (hh : BoundedTest h) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (hδ : ∀ i, tv (p i) (q i) ≤ ε i) :
    |expectation (tensor p) h - expectation (tensor q) h| ≤ radius ε := by
  exact HeterogeneousBootstrap.radius_sensitivity p q h ε hp hq hh hε0 hε1 hδ

/-- Corollary 4: clipped interval. -/
theorem support_interval {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (h : ((i : ι) → α i) → ℝ) (ε : ι → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i))
    (hh : BoundedTest h) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (hδ : ∀ i, tv (p i) (q i) ≤ ε i) :
    max 0 (expectation (tensor p) h - radius ε) ≤ expectation (tensor q) h ∧
      expectation (tensor q) h ≤ min 1 (expectation (tensor p) h + radius ε) := by
  exact HeterogeneousBootstrap.support_interval p q h ε hp hq hh hε0 hε1 hδ

/-- Theorem 5: bounded attaining test. -/
theorem offZero_bounded {ι : Type*} : BoundedTest (@offZero ι) := by
  exact HeterogeneousBootstrap.offZero_bounded

/-- Theorem 5: prescribed errors and attainment. -/
theorem product_bound_sharp {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) :
    (∀ i, IsLaw (bernoulli 0) ∧ IsLaw (bernoulli (d i)) ∧
      tv (bernoulli 0) (bernoulli (d i)) = d i) ∧
    expectation (tensor (fun _ : ι => bernoulli 0)) offZero = 0 ∧
    expectation (tensor (fun i => bernoulli (d i))) offZero = radius d := by
  exact HeterogeneousBootstrap.product_bound_sharp d h0 h1

end HeterogeneousBootstrapChallenge
