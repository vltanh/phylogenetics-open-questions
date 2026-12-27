module

public import OrderedDisplays.Defs

@[expose] public section

noncomputable section

namespace OrderedDisplays

variable {H K X L : Type}

/-- Prior weights and a family of lag kernels. -/
structure Chain (H : Type) where
  prior : H → ℝ
  jump : ℕ → H → H → ℝ

def binary (p r : ℝ) : Chain Bool where
  prior := leftMass p
  jump k u v := leftMass p v + r^k * ((if u = v then 1 else 0) - leftMass p v)

def trivialChain : Chain Unit where
  prior _ := 1
  jump _ _ _ := 1

namespace Chain

def prod (P : Chain H) (Q : Chain K) : Chain (H × K) where
  prior u := P.prior u.1 * Q.prior u.2
  jump k u v := P.jump k u.1 v.1 * Q.jump k u.2 v.2

variable [Fintype H]

open scoped Classical in
/-- A finite stationary chain, with powers given explicitly at each lag. -/
structure Stationary (P : Chain H) : Prop where
  prior_pos : ∀ i, 0 < P.prior i
  total : ∑ i, P.prior i = 1
  init : ∀ i j, P.jump 0 i j = if i = j then 1 else 0
  next : ∀ k i j, P.jump (k+1) i j = ∑ u, P.jump 1 i u * P.jump k u j
  nonneg : ∀ i j, 0 ≤ P.jump 1 i j
  row : ∀ k i, ∑ j, P.jump k i j = 1
  invariant : ∀ k j, ∑ i, P.prior i * P.jump k i j = P.prior j

def advance (P : Chain H) (k : ℕ) (f : H → ℝ) (h : H) : ℝ := ∑ i, P.jump k h i * f i

def invertible (P : Chain H) : Prop := Function.Injective (P.advance 1)

def mean (P : Chain H) (v : H → ℝ) : ℝ := ∑ i, P.prior i * v i

/-- Likelihood of observations at consecutive sites conditional on the initial state. -/
def likelihood (P : Chain H) (e : H → X → ℝ) : List X → H → ℝ
  | [] => 1
  | x :: xs => fun i => e i x * P.advance 1 (P.likelihood e xs) i

def law (P : Chain H) (e : H → X → ℝ) (word : List X) : ℝ :=
  P.mean (P.likelihood e word)

/-- A test applied to the sequence of conditional distribution vectors. -/
def test (P : Chain H) (e : H → X → ℝ) (w : List ((X → ℝ) → ℝ)) : ℝ :=
  P.law (fun i g => g (e i)) w

def pair (P : Chain H) (k : ℕ) (f g : H → ℝ) : ℝ :=
  P.mean fun i => f i * P.advance k g i

end Chain

/-- An experiment reads out a deterministic label from a hidden chain. -/
structure Experiment (L : Type) where
  State : Type
  finite : Fintype State
  chain : Chain State
  output : State → L

attribute [instance] Experiment.finite

abbrev join (p r : ℝ) (A B : Experiment L) : Experiment L where
  State := Bool × A.State × B.State
  finite := inferInstance
  chain := (binary p r).prod (A.chain.prod B.chain)
  output h := if h.1 then B.output h.2.2 else A.output h.2.1

def experiment : Hierarchy L → Experiment L
  | .leaf i => ⟨Unit,inferInstance,trivialChain,fun _ => i⟩
  | .fork p r a b => join p r (experiment a) (experiment b)

def siteLaw (s : Hierarchy (X → ℝ)) : List X → ℝ :=
  (experiment s).chain.law (experiment s).output

/-- A probability mass function on a finite alphabet. -/
def Distribution [Fintype X] (e : X → ℝ) : Prop := (∀ x, 0 ≤ e x) ∧ (∑ x, e x) = 1

def atom [DecidableEq L] (i j : L) : ℝ := if i = j then 1 else 0

end OrderedDisplays
