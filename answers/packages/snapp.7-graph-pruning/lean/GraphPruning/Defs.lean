module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped BigOperators
namespace GraphPruning

def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def evidenceWeight (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

def meanBit (p : ℝ) (f : Bool → ℝ) : ℝ :=
  (1 - p) * f false + p * f true

def meanPair (p : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  meanBit p (fun a => meanBit p (f a))

def oneCarrierDrift (x fromZero fromOne selection : ℝ) : ℝ :=
  fromZero * (1 - x) - fromOne * x + selection * x * (1 - x)

inductive Gate (n : ℕ) where
  | root : ℝ → Gate n
  | copy : Fin n → Gate n
  | select : Fin n → Fin n → Bool → Gate n

def selectType (favored a b : Bool) : Bool :=
  if favored then a || b else a && b

structure Graph (n : ℕ) where
  gate : Fin n → Gate n
  ordered : ∀ v, match gate v with
    | .root _ => True
    | .copy p => v < p
    | .select p q _ => v < p ∧ v < q ∧ p ≠ q

def detached {n : ℕ} (g : Graph n) : Finset (Fin n) :=
  Finset.univ.biUnion fun v =>
    match g.gate v with
    | .select _ q _ => {q}
    | _ => ∅

def gateWeight {n : ℕ} (g : Graph n) (x : Fin n → Bool) (v : Fin n) : ℝ :=
  match g.gate v with
  | .root p => bern p (x v)
  | .copy p => evidenceWeight (x v = x p)
  | .select p q favored => evidenceWeight (x v = selectType favored (x p) (x q))

def mass {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool) : ℝ :=
  ∑ x : Fin n → Bool,
    ∏ v : Fin n, (evidenceWeight (obs v = none ∨ obs v = some (x v))) * gateWeight g x v

def parentRule {n : ℕ} (g : Graph n) (fixed : ↥(detached g) → Bool) (v : Fin n) :
    Option (Fin n × (Bool → Bool)) :=
  match g.gate v with
  | .root _ => none
  | .copy p => some (p, id)
  | .select p q favored =>
      let second := if h : q ∈ detached g then fixed ⟨q, h⟩ else false
      some (p, fun a => selectType favored a second)

def localEvidence {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool)
    (fixed : ↥(detached g) → Bool) (v : Fin n) (b : Bool) : ℝ :=
  evidenceWeight (obs v = none ∨ obs v = some b) *
    (if h : v ∈ detached g then evidenceWeight (fixed ⟨v, h⟩ = b) else 1)

noncomputable def message {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool)
    (fixed : ↥(detached g) → Bool) : ℕ → Fin n → Bool → ℝ
  | 0, v, b => localEvidence g obs fixed v b
  | steps + 1, v, b =>
      localEvidence g obs fixed v b *
        ∏ c : Fin n, match parentRule g fixed c with
          | none => 1
          | some (p, rule) => if p = v then message g obs fixed steps c (rule b) else 1

noncomputable def forestMass {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool)
    (fixed : ↥(detached g) → Bool) : ℝ :=
  ∏ v : Fin n, match g.gate v with
    | .root p => meanBit p (message g obs fixed n v)
    | _ => 1

def yuleBirthMass (q : ℝ) (k : ℕ) : ℝ := q * (1 - q) ^ k

def acceptedProbability {G : Type*} [Fintype G] (ν keep : G → ℝ) : ℝ :=
  ∑ g : G, ν g * keep g

end GraphPruning
