import Mathlib

noncomputable section

/-! Definitions shared verbatim with the independent Palomar challenge.
`Tree` records only the binary shape. Haar and Yule masses below are the mass
of ONE labelled, nonplane topology having that shape, not shape probabilities.
The cited stochastic model formulas are background; the finite-law interface
states normalization explicitly and never postulates the correction conclusion. -/

namespace HaarCorrection

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def forks : Tree → ℕ
  | .leaf => 0
  | .fork a b => forks a + forks b + 1

def comb : ℕ → Tree
  | 0 => .leaf
  | n + 1 => .fork .leaf (comb n)

def Caterpillar : Tree → Prop
  | .leaf => True
  | .fork a b => (a = .leaf ∨ b = .leaf) ∧ Caterpillar a ∧ Caterpillar b

def treeProduct (f : ℕ → ℝ) : Tree → ℝ
  | .leaf => 1
  | .fork a b => f (forks a + forks b + 1) * treeProduct f a * treeProduct f b

def chain (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => f (n + 1) * chain f n

def factor (k : ℕ) : ℝ := ((2 : ℝ) ^ k - 1) / (k : ℝ)

def haar (t : Tree) : ℝ := treeProduct (fun k => ((2 : ℝ) ^ k - 1)⁻¹) t

def rawYule (t : Tree) : ℝ := treeProduct (fun k => (k : ℝ)⁻¹) t

def normalizer (N : ℕ) : ℝ := (2 : ℝ) ^ N / (Nat.factorial (N + 1) : ℝ)

def yule (t : Tree) : ℝ := normalizer (forks t) * rawYule t

def envelope (N : ℕ) : ℝ := normalizer N * chain factor N

def mersenne : ℕ → ℝ
  | 0 => 1
  | N + 1 => ((2 : ℝ) ^ (N + 1) - 1) * mersenne N

def triangle : ℕ → ℕ
  | 0 => 0
  | N + 1 => triangle N + N + 1

section FiniteLaws

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

structure ProbabilityPair (Ω : Type*) [Fintype Ω] where
  P : Ω → ℝ
  Q : Ω → ℝ
  p_pos : ∀ x, 0 < P x
  q_pos : ∀ x, 0 < Q x
  p_sum : ∑ x, P x = 1
  q_sum : ∑ x, Q x = 1

def ExactCorrection (L : ProbabilityPair Ω) (a : Ω → ℝ) (c : ℝ) : Prop :=
  (∀ x, 0 ≤ a x ∧ a x ≤ 1) ∧ ∀ x, L.Q x * a x = c * L.P x

def optimalAccept (L : ProbabilityPair Ω) (M : ℝ) (x : Ω) : ℝ :=
  L.P x / (M * L.Q x)

def flow (L : ProbabilityPair Ω) (x y : Ω) : ℝ :=
  min (L.P x * L.Q y) (L.P y * L.Q x)

def accepted (L : ProbabilityPair Ω) (x y : Ω) : ℝ := flow L x y / L.P x

def mhKernel (L : ProbabilityPair Ω) (x y : Ω) : ℝ :=
  accepted L x y + if x = y then 1 - ∑ z, accepted L x z else 0

def delta (x y : Ω) : ℝ := if x = y then 1 else 0

def mixture (P : Ω → ℝ) (x : Ω) (c : ℝ) (y : Ω) : ℝ :=
  c * delta x y + (1 - c) * P y

def advance (K : Ω → Ω → ℝ) (v : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x, v x * K x y

def lawAfter (K : Ω → Ω → ℝ) (x : Ω) : ℕ → Ω → ℝ
  | 0 => delta x
  | t + 1 => advance K (lawAfter K x t)

def totalVariation (u v : Ω → ℝ) : ℝ := (∑ x, |u x - v x|) / 2

def weightSecondMoment (L : ProbabilityPair Ω) : ℝ :=
  ∑ x, L.Q x * (L.P x / L.Q x) ^ 2

/-- Classical labelled-topology model interface. `N+1` is the leaf count.
The formulas are the stochastic background, not asserted conclusions. -/
structure HaarYuleModel (L : ProbabilityPair Ω) (N : ℕ) where
  shape : Ω → Tree
  size : ∀ x, forks (shape x) = N
  target : ∀ x, L.P x = yule (shape x)
  proposal : ∀ x, L.Q x = haar (shape x)
  has_caterpillar : ∃ x, Caterpillar (shape x)

end FiniteLaws
end HaarCorrection

-- End of verbatim independent definitions.

namespace HaarCorrectionChallenge

open HaarCorrection

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Lemma 2.1, inequality. Intentional independent challenge placeholder. -/
theorem product_le_chain {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b) (t : Tree) :
    treeProduct f t ≤ chain f (forks t) := by
  sorry

/-- Lemma 2.1, equality cases. Intentional independent challenge placeholder. -/
theorem product_eq_chain_iff {f : ℕ → ℝ}
    (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hm : ∀ a b, 1 ≤ a → a < b → f a < f b) (t : Tree) :
    treeProduct f t = chain f (forks t) ↔ Caterpillar t := by
  sorry

/-- Lemma 2.2, positivity. Intentional independent challenge placeholder. -/
theorem factor_pos (k : ℕ) (hk : 1 ≤ k) : 0 < factor k := by
  sorry

/-- Lemma 2.2, monotonicity. Intentional independent challenge placeholder. -/
theorem factor_strict (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) : factor a < factor b := by
  sorry

/-- Theorem 2.3, likelihood identity. Intentional independent challenge placeholder. -/
theorem likelihood_ratio (t : Tree) :
    yule t / haar t = normalizer (forks t) * treeProduct factor t := by
  sorry

/-- Theorem 2.3, sharp upper bound. Intentional independent challenge placeholder. -/
theorem likelihood_le_envelope (t : Tree) :
    yule t / haar t ≤ envelope (forks t) := by
  sorry

/-- Theorem 2.3, equality classification. Intentional independent challenge placeholder. -/
theorem likelihood_eq_envelope_iff (t : Tree) :
    yule t / haar t = envelope (forks t) ↔ Caterpillar t := by
  sorry

/-- Theorem 2.3, closed envelope. Intentional independent challenge placeholder. -/
theorem envelope_formula (N : ℕ) :
    envelope N = (2 : ℝ) ^ N * HaarCorrection.mersenne N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) := by
  sorry

/-- Theorem 2.3, one-topology caterpillar mass. Intentional independent challenge placeholder. -/
theorem yule_caterpillar_formula (t : Tree) (ht : Caterpillar t) :
    yule t = (2 : ℝ) ^ forks t /
      ((Nat.factorial (forks t + 1) : ℝ) * (Nat.factorial (forks t) : ℝ)) := by
  sorry

/-- Theorem 2.3, triangular exponent. Intentional independent challenge placeholder. -/
theorem triangle_identity (N : ℕ) : 2 * triangle N = N * (N + 1) := by
  sorry

/-- Theorem 2.3, explicit lower bound. Intentional independent challenge placeholder. -/
theorem envelope_explicit_lower (N : ℕ) :
    (2 : ℝ) ^ triangle N /
        ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) ≤ envelope N := by
  sorry

/-- Theorem 3.1, optimality. Intentional independent challenge placeholder. -/
theorem rejection_upper (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (x : Ω) (hx : L.P x = M * L.Q x) {a : Ω → ℝ} {c : ℝ}
    (hc : ExactCorrection L a c) : c ≤ 1 / M := by
  sorry

/-- Theorem 3.1, attainment. Intentional independent challenge placeholder. -/
theorem rejection_attained (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, L.P x ≤ M * L.Q x) :
    ExactCorrection L (optimalAccept L M) (1 / M) := by
  sorry

/-- Theorem 3.1, success probability. Intentional independent challenge placeholder. -/
theorem correction_success (L : ProbabilityPair Ω) {a : Ω → ℝ} {c : ℝ}
    (hc : ExactCorrection L a c) : (∑ x, L.Q x * a x) = c := by
  sorry

/-- Equation (3.2), standard independence-MH acceptance. Intentional independent challenge placeholder. -/
theorem accepted_standard (L : ProbabilityPair Ω) (x y : Ω) :
    accepted L x y = L.Q y *
      min 1 ((L.P y * L.Q x) / (L.P x * L.Q y)) := by
  sorry

/-- Proposition 3.2, stochastic kernel. Intentional independent challenge placeholder. -/
theorem mh_rows (L : ProbabilityPair Ω) (x : Ω) :
    (∀ y, 0 ≤ mhKernel L x y) ∧ (∑ y, mhKernel L x y) = 1 := by
  sorry

/-- Proposition 3.2, stationarity. Intentional independent challenge placeholder. -/
theorem mh_stationary (L : ProbabilityPair Ω) (y : Ω) :
    (∑ x, L.P x * mhKernel L x y) = L.P y := by
  sorry

/-- Proposition 3.2, exact maximizing row. Intentional independent challenge placeholder. -/
theorem mh_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x) :
    mhKernel L x = mixture L.P x (1 - 1 / M) := by
  sorry

/-- Proposition 3.2, exact law at every time. Intentional independent challenge placeholder. -/
theorem mh_law_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x)
    (t : ℕ) : lawAfter (mhKernel L) x t = mixture L.P x ((1 - 1 / M) ^ t) := by
  sorry

/-- Theorem 3.3, finite total-variation identity. Intentional independent challenge placeholder. -/
theorem mixture_tv (L : ProbabilityPair Ω) (x : Ω) {c : ℝ} (hc : 0 ≤ c) :
    totalVariation (mixture L.P x c) L.P = c * (1 - L.P x) := by
  sorry

/-- Theorem 3.3, exact total variation. Intentional independent challenge placeholder. -/
theorem mh_tv_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x)
    (t : ℕ) : totalVariation (lawAfter (mhKernel L) x t) L.P =
      (1 - L.P x) * (1 - 1 / M) ^ t := by
  sorry

/-- Proposition 3.4, one-state second moment. Intentional independent challenge placeholder. -/
theorem importance_lower (L : ProbabilityPair Ω) {M : ℝ}
    (x : Ω) (hx : L.P x = M * L.Q x) : L.P x * M ≤ weightSecondMoment L := by
  sorry

/-- Proposition 3.4, maximizing-set second moment. Intentional independent challenge placeholder. -/
theorem importance_maxset_lower (L : ProbabilityPair Ω) {M : ℝ} (C : Finset Ω)
    (hC : ∀ x ∈ C, L.P x = M * L.Q x) :
    M * (∑ x ∈ C, L.P x) ≤ weightSecondMoment L := by
  sorry

/-- Theorem 2.3, explicit labelled-model interface. Intentional independent challenge placeholder. -/
theorem model_envelope (L : ProbabilityPair Ω) (N : ℕ) (H : HaarYuleModel L N) :
    (∀ x, L.P x ≤ envelope N * L.Q x) ∧
    (∀ x, L.P x = envelope N * L.Q x ↔ Caterpillar (H.shape x)) := by
  sorry

/-- Theorem 3.1, Haar-to-Yule specialization. Intentional independent challenge placeholder. -/
theorem model_optimal_rejection (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ExactCorrection L (optimalAccept L (envelope N)) (1 / envelope N) ∧
    ∀ (a : Ω → ℝ) (c : ℝ), ExactCorrection L a c → c ≤ 1 / envelope N := by
  sorry

/-- Theorem 3.3, Haar-to-Yule specialization. Intentional independent challenge placeholder. -/
theorem model_mh_caterpillar (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) (x : Ω) (hx : Caterpillar (H.shape x)) (t : ℕ) :
    totalVariation (lawAfter (mhKernel L) x t) L.P =
      (1 - (2 : ℝ) ^ N /
        ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) *
      (1 - 1 / envelope N) ^ t := by
  sorry

/-- Proposition 3.4, Haar-to-Yule second moment. Intentional independent challenge placeholder. -/
theorem model_importance_lower (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ((2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) * envelope N ≤
      weightSecondMoment L := by
  sorry

/-- Proposition 3.4, explicit growth bound. Intentional independent challenge placeholder. -/
theorem model_importance_explicit (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ((2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) *
    ((2 : ℝ) ^ triangle N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) ≤
      weightSecondMoment L := by
  sorry

/-- Proposition 3.4, stronger bound under explicit classical labelling count. Intentional independent challenge placeholder. -/
theorem model_all_caterpillar_importance (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) (C : Finset Ω)
    (hC : ∀ x ∈ C, Caterpillar (H.shape x))
    (hcard : (C.card : ℝ) = (Nat.factorial (N + 1) : ℝ) / 2) :
    ((2 : ℝ) ^ N / (2 * (Nat.factorial N : ℝ))) * envelope N ≤
      weightSecondMoment L := by
  sorry

end HaarCorrectionChallenge
