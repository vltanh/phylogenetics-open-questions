import Mathlib

/-! Four-taxon finite general Markov laws and the separating witnesses. -/

noncomputable section
open scoped BigOperators

namespace QuartetTopology

inductive Split
  | A
  | B
  | C
  deriving DecidableEq, Fintype

abbrev Pattern (q : ℕ) := Fin 4 → Fin q
abbrev Tensor (q : ℕ) := Pattern q → ℝ
abbrev Kernel (q : ℕ) := Matrix (Fin q) (Fin q) ℝ

def IsPrior {q : ℕ} (p : Fin q → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def IsStochastic {q : ℕ} (M : Kernel q) : Prop :=
  ∀ i, IsPrior (M i)

def PositiveKernel {q : ℕ} (M : Kernel q) : Prop :=
  (∀ i j, 0 < M i j) ∧ M.det ≠ 0

structure Component (q : ℕ) where
  prior : Fin q → ℝ
  central : Kernel q
  pendant : Fin 4 → Kernel q

def Component.isStochastic {q : ℕ} (p : Component q) : Prop :=
  IsPrior p.prior ∧ IsStochastic p.central ∧ ∀ i, IsStochastic (p.pendant i)

def Component.isPositive {q : ℕ} (p : Component q) : Prop :=
  p.isStochastic ∧ (∀ i, 0 < p.prior i) ∧ PositiveKernel p.central ∧
    ∀ i, PositiveKernel (p.pendant i)

def isFirstSide (split : Split) (leaf : Fin 4) : Bool :=
  match split with
  | .A => leaf == 0 || leaf == 1
  | .B => leaf == 0 || leaf == 2
  | .C => leaf == 0 || leaf == 3

def componentLaw {q : ℕ} (s : Split) (p : Component q) : Tensor q :=
  fun x => ∑ h : Fin q, ∑ k : Fin q, p.prior h * p.central h k *
    ∏ i : Fin 4, p.pendant i (if isFirstSide s i then h else k) (x i)

structure Mixture (q : ℕ) where
  weight : ℝ
  first : Component q
  second : Component q

def Mixture.isStochastic {q : ℕ} (m : Mixture q) : Prop :=
  0 ≤ m.weight ∧ m.weight ≤ 1 ∧ m.first.isStochastic ∧ m.second.isStochastic

def Mixture.isPositive {q : ℕ} (m : Mixture q) : Prop :=
  0 < m.weight ∧ m.weight < 1 ∧ m.first.isPositive ∧ m.second.isPositive

def mixtureLaw {q : ℕ} (s t : Split) (m : Mixture q) : Tensor q :=
  fun x => m.weight * componentLaw s m.first x +
    (1 - m.weight) * componentLaw t m.second x

def IsProbability {q : ℕ} (p : Tensor q) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def Within {q : ℕ} (p z : Tensor q) (ε : ℝ) : Prop :=
  ∀ x, |p x - z x| ≤ ε

def WithinOpen {q : ℕ} (p z : Tensor q) (ε : ℝ) : Prop :=
  ∀ x, |p x - z x| < ε

def PairAB (s t : Split) : Prop :=
  (s = .A ∧ t = .B) ∨ (s = .B ∧ t = .A)

def hasPositiveRepresentation {q : ℕ} (s t : Split) (p : Tensor q) : Prop :=
  ∃ m : Mixture q, m.isPositive ∧ mixtureLaw s t m = p

def firstMass {q : ℕ} (x : Pattern q) : ℕ :=
  if x 0 = x 1 ∧ x 2 = x 3 then
    if x 0 = x 2 then 4*q
    else if (x 0).val = 0 ∧ (x 2).val = 2 ∨ (x 0).val = 2 ∧ (x 2).val = 0
      then 2 else 1
  else 0

def secondMass {q : ℕ} (x : Pattern q) : ℕ :=
  if x 0 = x 2 ∧ x 1 = x 3 then
    if x 0 = x 1 then 4*q
    else if (x 0).val = 0 ∧ (x 1).val = 1 ∨ (x 0).val = 1 ∧ (x 1).val = 0
      then 2 else 1
  else 0

def normalizer (q : ℕ) : ℕ := 8*q^2 + 2*q*(q-1) + 4

def witness (q : ℕ) : Tensor q :=
  fun x => ((firstMass x + secondMass x : ℕ) : ℝ) / (normalizer q : ℝ)

def witnessRadius (q : ℕ) : ℝ :=
  1 / (16 * (q : ℝ)^2 * (normalizer q : ℝ))

def Component.close {q : ℕ} (p z : Component q) (η : ℝ) : Prop :=
  (∀ i, |p.prior i - z.prior i| < η) ∧
    (∀ i j, |p.central i j - z.central i j| < η) ∧
    ∀ l i j, |p.pendant l i j - z.pendant l i j| < η

def Mixture.close {q : ℕ} (m z : Mixture q) (η : ℝ) : Prop :=
  |m.weight - z.weight| < η ∧ m.first.close z.first η ∧ m.second.close z.second η

/-! Exact calculation of the binary Jacobian minor modulo 1009. -/

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def binaryParameter (i : ℕ) : ZMod 1009 :=
  (([57, 23, 12, 78, 13, 64, 35, 79, 32, 67, 42, 94, 61, 18, 72, 37, 89,
      41, 63, 21, 81].getD i 0 : ℕ) : ZMod 1009) / (101 : ZMod 1009)

abbrev Factor := ℕ × Bool

def value (f : Factor) : ZMod 1009 :=
  if f.2 then binaryParameter f.1 else 1 - binaryParameter f.1

def productValue : List Factor → ZMod 1009
  | [] => 1
  | f :: rest => value f * productValue rest

def productDerivative (j : ℕ) : List Factor → ZMod 1009
  | [] => 0
  | f :: rest =>
    (if f.1 = j then (if f.2 then 1 else -1) else 0) * productValue rest +
      value f * productDerivative j rest

def bitAt (pattern leaf : ℕ) : Bool :=
  ((pattern / 2^(3-leaf)) % 2 == 1)

def quartetFactors (pattern h k : ℕ) : List Factor :=
  [(0, true), (1, h == 1), (2+h, k == 1)] ++
    (List.range 4).map (fun i => (4 + 2*i + (if i < 2 then h else k), bitAt pattern i))

def starFactors (pattern h : ℕ) : List Factor :=
  [(0, false), (12, h == 1)] ++
    (List.range 4).map (fun i => (13 + 2*i + h, bitAt pattern i))

def binaryMinor : Matrix (Fin 15) (Fin 15) (ZMod 1009) :=
  fun i j =>
    (∑ h : Fin 2, ∑ k : Fin 2, productDerivative j.val (quartetFactors i.val h.val k.val)) +
      (∑ h : Fin 2, productDerivative j.val (starFactors i.val h.val))

end QuartetTopology
