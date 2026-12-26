import Mathlib

/-! Definitions for an explicit stationary binary quartet experiment.
The true split is 01|23. The edge order is a,b,t,c,d, with t internal.
All probabilities are finite sums of products of transition probabilities.
-/

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace CavenderCalibration

abbrev Pattern := Bool × Bool × Bool × Bool
abbrev Corner := Bool × Bool × Bool × Bool × Bool

structure Params where
  p : ℝ
  a : ℝ
  b : ℝ
  t : ℝ
  c : ℝ
  d : ℝ

def Valid (m : Params) : Prop :=
  0 ≤ m.p ∧ m.p ≤ 1 ∧ 0 ≤ m.a ∧ m.a ≤ 1 ∧
  0 ≤ m.b ∧ m.b ≤ 1 ∧ 0 ≤ m.t ∧ m.t ≤ 1 ∧
  0 ≤ m.c ∧ m.c ≤ 1 ∧ 0 ≤ m.d ∧ m.d ≤ 1

def stationary (p : ℝ) (s : Bool) : ℝ := if s then p else 1 - p

/-- Retain the parent with probability r; otherwise draw independently from π. -/
def transition (p r : ℝ) (s z : Bool) : ℝ :=
  r * (if s = z then 1 else 0) + (1 - r) * stationary p z

/-- Actual two-hidden-state sum on the five-edge quartet. -/
def siteProb (m : Params) (x : Pattern) : ℝ :=
  ∑ r : Bool, ∑ s : Bool,
    stationary m.p r * transition m.p m.a r x.1 *
    transition m.p m.b r x.2.1 * transition m.p m.t r s *
    transition m.p m.c s x.2.2.1 * transition m.p m.d s x.2.2.2

def variablePattern (x : Pattern) : Bool :=
  !(x.1 == x.2.1 && x.1 == x.2.2.1 && x.1 == x.2.2.2)

def supportTrue (x : Pattern) : Bool :=
  x.1 == x.2.1 && x.2.2.1 == x.2.2.2 && !(x.1 == x.2.2.1)

def supportA (x : Pattern) : Bool :=
  x.1 == x.2.2.1 && x.2.1 == x.2.2.2 && !(x.1 == x.2.1)

def supportB (x : Pattern) : Bool :=
  x.1 == x.2.2.2 && x.2.1 == x.2.2.1 && !(x.1 == x.2.1)

def wrongPattern (x : Pattern) : Bool := supportA x || supportB x

def variableMass (m : Params) : ℝ :=
  ∑ x : Pattern, if variablePattern x then siteProb m x else 0

def wrongMass (m : Params) : ℝ :=
  ∑ x : Pattern, if wrongPattern x then siteProb m x else 0

def endpoint (b : Bool) : ℝ := if b then 1 else 0

def cornerParams (m : Params) (z : Corner) : Params :=
  ⟨m.p, endpoint z.1, endpoint z.2.1, endpoint z.2.2.1,
    endpoint z.2.2.2.1, endpoint z.2.2.2.2⟩

def bernoulliWeight (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

def cornerWeight (m : Params) (z : Corner) : ℝ :=
  bernoulliWeight m.a z.1 * bernoulliWeight m.b z.2.1 *
  bernoulliWeight m.t z.2.2.1 * bernoulliWeight m.c z.2.2.2.1 *
  bernoulliWeight m.d z.2.2.2.2

/-- A site has genuine stationary Markov parameters and a positive ascertainment probability. -/
structure Site where
  params : Params
  valid : Valid params
  variable_pos : 0 < variableMass params

/-- Sampling a site conditional on its being nonconstant. -/
def law (s : Site) (x : Pattern) : ℝ :=
  if variablePattern x then siteProb s.params x / variableMass s.params else 0

def wrongRate (s : Site) : ℝ :=
  ∑ x : Pattern, if wrongPattern x then law s x else 0

/-- A fixed-length experiment permits arbitrary dependence through observed history.
Every conditional site is still the explicit, stationary, ascertained quartet law. -/
inductive Experiment : ℕ → Type
  | stop : Experiment 0
  | step {n : ℕ} (site : Site) (next : Pattern → Experiment n) : Experiment (n + 1)

/-- Finite expectation under the actual product of the history-dependent conditional laws. -/
def run : {n : ℕ} → Experiment n → (List Pattern → ℝ) → ℝ
  | _, .stop, f => f []
  | _, .step s next, f => ∑ x : Pattern, law s x * run (next x) (fun xs => f (x :: xs))

def count (p : Pattern → Bool) : List Pattern → ℕ
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + count p xs

def change (x y : Bool) : ℕ := if x = y then 0 else 1

/-- Number of edge changes for one extension to the two internal vertices. -/
def extensionCost (x : Pattern) (r s : Bool) : ℕ :=
  change r x.1 + change r x.2.1 + change r s +
  change s x.2.2.1 + change s x.2.2.2

/-- Actual binary parsimony, minimizing over all four internal-state assignments. -/
def parsimonyTrue (x : Pattern) : ℕ :=
  min (min (extensionCost x false false) (extensionCost x false true))
    (min (extensionCost x true false) (extensionCost x true true))

def parsimonyA (x : Pattern) : ℕ :=
  parsimonyTrue (x.1, x.2.2.1, x.2.1, x.2.2.2)

def parsimonyB (x : Pattern) : ℕ :=
  parsimonyTrue (x.1, x.2.2.2, x.2.1, x.2.2.1)

def totalScore (f : Pattern → ℕ) : List Pattern → ℕ
  | [] => 0
  | x :: xs => f x + totalScore f xs

/-- At k>0, an incorrect quartet uniquely wins and beats the runner-up by at least k. -/
def selectedError (xs : List Pattern) (k : ℕ) : Prop :=
  (totalScore parsimonyA xs + k ≤ totalScore parsimonyTrue xs ∧
    totalScore parsimonyA xs + k ≤ totalScore parsimonyB xs) ∨
  (totalScore parsimonyB xs + k ≤ totalScore parsimonyTrue xs ∧
    totalScore parsimonyB xs + k ≤ totalScore parsimonyA xs)

instance (xs : List Pattern) (k : ℕ) : Decidable (selectedError xs k) := by
  unfold selectedError
  infer_instance

def errorProbability {n : ℕ} (E : Experiment n) (k : ℕ) : ℝ :=
  run E (fun xs => if selectedError xs k then 1 else 0)

def countTail {n : ℕ} (E : Experiment n) (k : ℕ) : ℝ :=
  run E (fun xs => if k ≤ count wrongPattern xs then 1 else 0)

/-- Binomial(n,1/3) upper tail, defined by its exact finite recursion. -/
def binTail : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (1 / 3) * binTail n k + (2 / 3) * binTail n (k + 1)

def worstParams : Params := ⟨1 / 2, 1, 0, 1, 1, 0⟩

def worstSite : Site where
  params := worstParams
  valid := by norm_num [Valid, worstParams]
  variable_pos := by
    norm_num [variableMass, siteProb, stationary, transition, variablePattern,
      worstParams, Fintype.sum_prod_type, Fintype.sum_bool]

def worstExperiment : (n : ℕ) → Experiment n
  | 0 => .stop
  | n + 1 => .step worstSite (fun _ => worstExperiment n)

def Allowed (x : Pattern) : Prop := supportTrue x = false ∧ supportB x = false

/-- One worst-case character is copied n times: same valid marginal, different dependence. -/
def repeatedError (n k : ℕ) : ℝ :=
  ∑ x : Pattern, law worstSite x *
    (if selectedError (List.replicate n x) k then 1 else 0)

end CavenderCalibration
-- END SHARED DEFINITIONS
