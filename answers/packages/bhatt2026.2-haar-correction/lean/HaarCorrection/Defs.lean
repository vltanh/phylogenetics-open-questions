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
