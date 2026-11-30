import Mathlib

/-! Finite likelihood, finite iid sampling, and distances used by the draft. -/

namespace ShrinkingEdgeChallenge
open scoped BigOperators
noncomputable section

def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def size {α : Type*} [Fintype α] (c : α → ℕ) : ℕ := ∑ a, c a

def empirical {α : Type*} [Fintype α] (c : α → ℕ) (a : α) : ℝ :=
  (c a : ℝ) / size c

def likelihood {α : Type*} [Fintype α] (c : α → ℕ) (q : α → ℝ) : ℝ :=
  ∏ a, q a ^ c a

def pearson {α : Type*} [Fintype α] (p h : α → ℝ) : ℝ :=
  ∑ a, (h a - p a) ^ 2 / p a

def l1 {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ a, |p a - q a|

def rootRatio {α : Type*} (p q : α → ℝ) (a : α) : ℝ :=
  Real.sqrt (q a / p a)

def hellingerSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * (rootRatio p q a - 1) ^ 2

/-- A sample is an ordered tuple, defined recursively to make the iid sum explicit. -/
def Sample (α : Type*) : ℕ → Type _
  | 0 => Unit
  | n + 1 => α × Sample α n

def counts {α : Type*} [DecidableEq α] : {n : ℕ} → Sample α n → α → ℕ
  | 0, _, _ => 0
  | _ + 1, w, a => (if w.1 = a then 1 else 0) + counts w.2 a

/-- The actual finite iid expectation, with no moment assumptions. -/
def expect {α : Type*} [Fintype α] (p : α → ℝ) :
    (n : ℕ) → (Sample α n → ℝ) → ℝ
  | 0, f => f ()
  | n + 1, f => ∑ a, p a * expect p n (fun w => f (a, w))

def probability {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ)
    (event : Sample α n → Prop) : ℝ := by
  classical
  exact expect p n (fun w => if event w then 1 else 0)

/-- Failure means that some member of the wrong-model class beats the true law.
It contains every wrong maximum-likelihood choice, including ties. -/
def badFit {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (wrong : (α → ℝ) → Prop) {n : ℕ} (w : Sample α n) : Prop :=
  ∃ q, wrong q ∧ likelihood (counts w) p ≤ likelihood (counts w) q


abbrev Pattern (r : ℕ) := Fin r × Fin r × Fin r × Fin r

/-- Symmetric equal-input transition with retention `a`. -/
def kernel (r : ℕ) (a : ℝ) (i j : Fin r) : ℝ :=
  (if i = j then a else 0) + (1 - a) / r

def tensor4 {α : Type*} (f₀ f₁ f₂ f₃ : α → ℝ) (x : α × α × α × α) : ℝ :=
  f₀ x.1 * f₁ x.2.1 * f₂ x.2.2.1 * f₃ x.2.2.2

/-- Actual joint law of the two internal states. -/
def hiddenLaw (r : ℕ) (y : ℝ) (h : Fin r × Fin r) : ℝ :=
  (r : ℝ)⁻¹ * kernel r y h.1 h.2

/-- Hidden-state sum on the five-edge quartet `01|23`; edge order is a,b,y,c,d. -/
def quartetLaw (r : ℕ) (a b y c d : ℝ) (x : Pattern r) : ℝ :=
  ∑ h : Fin r × Fin r, hiddenLaw r y h *
    tensor4 (kernel r a h.1) (kernel r b h.1)
      (kernel r c h.2) (kernel r d h.2) x

def ValidEdges (a b y c d : ℝ) : Prop :=
  a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
  y ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ Set.Icc (0 : ℝ) 1 ∧ d ∈ Set.Icc (0 : ℝ) 1

def leaf {r : ℕ} (x : Pattern r) (i : Fin 4) : Fin r :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2] i

def corr (r : ℕ) (p : Pattern r → ℝ) (i j : Fin 4) : ℝ :=
  ((r : ℝ) * (∑ x, if leaf x i = leaf x j then p x else 0) - 1) / (r - 1 : ℝ)

def swap12 (r : ℕ) : Pattern r ≃ Pattern r where
  toFun x := (x.1, x.2.2.1, x.2.1, x.2.2.2)
  invFun x := (x.1, x.2.2.1, x.2.1, x.2.2.2)
  left_inv x := by rcases x with ⟨a,b,c,d⟩; rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

def swap13 (r : ℕ) : Pattern r ≃ Pattern r where
  toFun x := (x.1, x.2.2.2, x.2.2.1, x.2.1)
  invFun x := (x.1, x.2.2.2, x.2.2.1, x.2.1)
  left_inv x := by rcases x with ⟨a,b,c,d⟩; rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

/-- Topology index 0,1,2 denotes 01|23, 02|13, 03|12. Pendant parameters retain
their leaf labels under each permutation. All five fitted parameters are free. -/
def topologyLaw (r : ℕ) (τ : Fin 3) (a b y c d : ℝ) : Pattern r → ℝ :=
  if τ = 0 then quartetLaw r a b y c d
  else if τ = 1 then fun x => quartetLaw r a c y b d (swap12 r x)
  else fun x => quartetLaw r a d y c b (swap13 r x)

def gap2 (r : ℕ) (p : Pattern r → ℝ) : ℝ :=
  corr r p 0 1 * corr r p 2 3 - corr r p 0 3 * corr r p 1 2

def gap3 (r : ℕ) (p : Pattern r → ℝ) : ℝ :=
  corr r p 0 1 * corr r p 2 3 - corr r p 0 2 * corr r p 1 3


def wrongQuartet (r : ℕ) (q : Pattern r → ℝ) : Prop :=
  ∃ τ : Fin 3, τ ≠ 0 ∧ ∃ a b y c d : ℝ,
    ValidEdges a b y c d ∧ q = topologyLaw r τ a b y c d

structure QuartetFit where
  topology : Fin 3
  a : ℝ
  b : ℝ
  y : ℝ
  c : ℝ
  d : ℝ

def fittedLaw (r : ℕ) (f : QuartetFit) : Pattern r → ℝ :=
  topologyLaw r f.topology f.a f.b f.y f.c f.d

/-- Global ML over all topologies and all five continuous edge parameters. -/
def IsMLQuartet (r : ℕ) (counts : Pattern r → ℕ) (f : QuartetFit) : Prop :=
  ValidEdges f.a f.b f.y f.c f.d ∧
  ∀ (τ : Fin 3) (a b y c d : ℝ), ValidEdges a b y c d →
    likelihood counts (topologyLaw r τ a b y c d) ≤ likelihood counts (fittedLaw r f)

def quartetRisk (r : ℕ) (a b y c d : ℝ) (n : ℕ) : ℝ :=
  probability (quartetLaw r a b y c d) n
    (badFit (quartetLaw r a b y c d) (wrongQuartet r))

open Filter


theorem likelihood_support {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hfit : likelihood c p ≤ likelihood c q) (a : α) (hc : 0 < c a) :
    0 < q a := by
  sorry

theorem likelihood_log_score {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    0 ≤ ∑ a, empirical c a * Real.log (q a / p a) := by
  sorry

theorem likelihood_affinity {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    1 ≤ ∑ a, empirical c a * rootRatio p q a := by
  sorry

theorem likelihood_hellinger_bound {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    hellingerSq p q ≤ 4 * pearson p (empirical c) := by
  sorry

theorem likelihood_l1_bound {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    l1 p q ^ 2 ≤ 16 * pearson p (empirical c) := by
  sorry

theorem expected_count {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (a : α) :
    expect p n (fun w => (counts w a : ℝ)) = n * p a := by
  sorry

theorem expected_count_square {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (n : ℕ) (a : α) :
    expect p n (fun w => (counts w a : ℝ) ^ 2) =
      n * p a + (n : ℝ) * (n - 1 : ℝ) * p a ^ 2 := by
  sorry

theorem expected_pearson {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (n : ℕ) (hn : 0 < n) :
    expect p n (fun w => pearson p (empirical (counts w))) =
      ((Fintype.card α : ℝ) - 1) / n := by
  sorry

theorem bad_fit_risk {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a)
    (wrong : (α → ℝ) → Prop) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hwrong : ∀ q, wrong q → IsLaw q ∧ δ ≤ L * l1 p q)
    (n : ℕ) (hn : 0 < n) :
    probability p n (badFit p wrong) ≤
      16 * L ^ 2 * ((Fintype.card α : ℝ) - 1) / ((n : ℝ) * δ ^ 2) := by
  sorry

theorem kernel_comp (r : ℕ) (hr : 0 < r) (a b : ℝ) (i k : Fin r) :
    (∑ j, kernel r a i j * kernel r b j k) = kernel r (a * b) i k := by
  sorry

theorem quartetLaw_isLaw (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) : IsLaw (quartetLaw r a b y c d) := by
  sorry

theorem quartetLaw_pos (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (x : Pattern r) : 0 < quartetLaw r a b y c d x := by
  sorry

theorem quartet_correlations (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    corr r (quartetLaw r a b y c d) 0 1 = a*b ∧
    corr r (quartetLaw r a b y c d) 0 2 = y*(a*c) ∧
    corr r (quartetLaw r a b y c d) 0 3 = y*(a*d) ∧
    corr r (quartetLaw r a b y c d) 1 2 = y*(b*c) ∧
    corr r (quartetLaw r a b y c d) 1 3 = y*(b*d) ∧
    corr r (quartetLaw r a b y c d) 2 3 = c*d := by
  sorry

theorem gap2_true (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap2 r (quartetLaw r a b y c d) = a*b*c*d*(1-y^2) := by
  sorry

theorem gap3_true (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap3 r (quartetLaw r a b y c d) = a*b*c*d*(1-y^2) := by
  sorry

theorem gap2_wrong (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap2 r (topologyLaw r 1 a b y c d) = 0 := by
  sorry

theorem gap3_wrong (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap3 r (topologyLaw r 2 a b y c d) = 0 := by
  sorry

theorem corr_abs_le_one (r : ℕ) (hr : 2 ≤ r) (p : Pattern r → ℝ)
    (hp : IsLaw p) (i j : Fin 4) : |corr r p i j| ≤ 1 := by
  sorry

theorem corr_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (i j : Fin 4) :
    |corr r p i j - corr r q i j| ≤ ((r : ℝ) / (r - 1)) * l1 p q := by
  sorry

theorem gap2_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |gap2 r p - gap2 r q| ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by
  sorry

theorem gap3_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |gap3 r p - gap3 r q| ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by
  sorry

theorem wrong_quartet_separation (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (hδ : 0 < a*b*c*d*(1-y^2))
    (q : Pattern r → ℝ) (hw : wrongQuartet r q) :
    IsLaw q ∧ a*b*c*d*(1-y^2) ≤ (4 * (r : ℝ) / (r - 1)) *
      l1 (quartetLaw r a b y c d) q := by
  sorry

theorem ml_quartet_exists (r : ℕ) (c₀ : Pattern r → ℕ) :
    ∃ f : QuartetFit, IsMLQuartet r c₀ f := by
  sorry

theorem quartet_risk_bound (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (hδ : 0 < a*b*c*d*(1-y^2))
    (n : ℕ) (hn : 0 < n) :
    quartetRisk r a b y c d n ≤
      256 * ((r : ℝ) / (r - 1)) ^ 2 * ((r : ℝ) ^ 4 - 1) /
      ((n : ℝ) * (a*b*c*d*(1-y^2)) ^ 2) := by
  sorry

theorem wrong_maximum_implies_bad (r : ℕ) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (n : ℕ) (w : Sample (Pattern r) n)
    (f : QuartetFit) (hf : IsMLQuartet r (counts w) f) (ht : f.topology ≠ 0) :
    badFit (quartetLaw r a b y c d) (wrongQuartet r) w := by
  sorry

theorem ml_wrong_probability_le_risk (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (n : ℕ) (est : Sample (Pattern r) n → QuartetFit)
    (hest : ∀ w, IsMLQuartet r (counts w) (est w)) :
    probability (quartetLaw r a b y c d) n (fun w => (est w).topology ≠ 0) ≤
      quartetRisk r a b y c d n := by
  sorry

theorem ml_topology_risk_bound (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (hδ : 0 < a*b*c*d*(1-y^2))
    (n : ℕ) (hn : 0 < n) (est : Sample (Pattern r) n → QuartetFit)
    (hest : ∀ w, IsMLQuartet r (counts w) (est w)) :
    probability (quartetLaw r a b y c d) n (fun w => (est w).topology ≠ 0) ≤
      256 * ((r : ℝ) / (r - 1)) ^ 2 * ((r : ℝ) ^ 4 - 1) /
      ((n : ℝ) * (a*b*c*d*(1-y^2)) ^ 2) := by
  sorry

theorem shrinking_signal_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hδ : ∀ n, 0 < a n*b n*c n*d n*(1-y n^2))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) *
      (a n*b n*c n*d n*(1-y n^2)) ^ 2) atTop atTop) :
    Tendsto (fun n => quartetRisk r (a n) (b n) (y n) (c n) (d n) n) atTop (𝓝 0) := by
  sorry

theorem root_n_edge_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hy : ∀ n, y n < 1) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (1-y n)^2) atTop atTop) :
    Tendsto (fun n => quartetRisk r (a n) (b n) (y n) (c n) (d n) n) atTop (𝓝 0) := by
  sorry

theorem exp_edge_comparison (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  sorry

theorem length_scale_to_fidelity (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ᶠ n in atTop, t n ≤ 1)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-t n)) ^ 2) atTop atTop := by
  sorry

theorem ml_success_tends_one (r : ℕ) (hr : 2 ≤ r)
    (a b y c d : ℕ → ℝ) (h : ∀ n, ValidEdges (a n) (b n) (y n) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (hy : ∀ n, y n < 1) (A : ℝ) (hA : 0 < A)
    (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (1-y n)^2) atTop atTop)
    (est : (n : ℕ) → Sample (Pattern r) n → QuartetFit)
    (hest : ∀ n w, IsMLQuartet r (counts w) (est n w)) :
    Tendsto (fun n => probability (quartetLaw r (a n) (b n) (y n) (c n) (d n)) n
      (fun w => (est n w).topology = 0)) atTop (𝓝 1) := by
  sorry

theorem shrinking_length_ml_consistency (r : ℕ) (hr : 2 ≤ r)
    (a b t c d : ℕ → ℝ)
    (h : ∀ n, ValidEdges (a n) (b n) (Real.exp (-t n)) (c n) (d n))
    (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1)
    (hc : ∀ n, c n < 1) (hd : ∀ n, d n < 1)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (A : ℝ) (hA : 0 < A) (hprod : ∀ n, A ≤ a n*b n*c n*d n)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n ^ 2) atTop atTop)
    (est : (n : ℕ) → Sample (Pattern r) n → QuartetFit)
    (hest : ∀ n w, IsMLQuartet r (counts w) (est n w)) :
    Tendsto (fun n => probability
      (quartetLaw r (a n) (b n) (Real.exp (-t n)) (c n) (d n)) n
      (fun w => (est n w).topology = 0)) atTop (𝓝 1) := by
  sorry
end
end ShrinkingEdgeChallenge
