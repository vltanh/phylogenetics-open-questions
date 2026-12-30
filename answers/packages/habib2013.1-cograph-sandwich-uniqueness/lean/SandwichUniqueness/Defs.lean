module

public import Mathlib

/-!
Concrete finite-set definitions for minimal graph-sandwich uniqueness.
Source-reviewed draft; this project has not been compiled in this research turn.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace SandwichUniqueness

variable {α : Type*} [DecidableEq α]

def Feasible (P : Finset α → Prop) (L U H : Finset α) : Prop :=
  L ⊆ H ∧ H ⊆ U ∧ P H

def HasSolution (P : Finset α → Prop) (L U : Finset α) : Prop :=
  ∃ H, Feasible P L U H

def Minimal (P : Finset α → Prop) (L U H : Finset α) : Prop :=
  Feasible P L U H ∧ ∀ K, Feasible P L U K → K ⊆ H → H ⊆ K

noncomputable def core (P : Finset α → Prop) (L U : Finset α) : Finset α :=
  by
    classical
    exact U.filter (fun e => ∀ H, Feasible P L U H → e ∈ H)

def OracleCorrect (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) : Prop :=
  ∀ L U, oracle L U = true ↔ HasSolution P L U

def oracleCore (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) : Finset α :=
  L ∪ (U \ L).filter (fun e => oracle L (U.erase e) = false)

noncomputable def coreQueries (L U : Finset α) : List (Finset α × Finset α) :=
  (L, U) :: (U \ L).toList.map (fun e => (L, U.erase e))

def pruneStep (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) (e : α) : Finset α :=
  if oracle L (U.erase e) = true then U.erase e else U

def prune (oracle : Finset α → Finset α → Bool) (L : Finset α) :
    List α → Finset α → Finset α
  | [], U => U
  | e :: rest, U => prune oracle L rest (pruneStep oracle L U e)

noncomputable def minimalOutput (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) : Finset α :=
  prune oracle L (U \ L).toList U

def pruneWithCost (oracle : Finset α → Finset α → Bool) (L : Finset α) :
    List α → Finset α → Finset α × ℕ
  | [], U => (U, 0)
  | e :: rest, U =>
      let answer := pruneWithCost oracle L rest (pruneStep oracle L U e)
      (answer.1, answer.2 + 1)

inductive Classification
  | infeasible
  | uniqueMinimal
  | ambiguous
  deriving DecidableEq

noncomputable def classify (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (L U : Finset α) : Classification :=
  by
    classical
    exact if oracle L U = true then
      if P (oracleCore oracle L U) then .uniqueMinimal else .ambiguous
    else .infeasible

abbrev Edge (n : ℕ) := Fin n × Fin n

def edgeUniverse (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.1 < e.2)

def Adj {n : ℕ} (H : Finset (Edge n)) (a b : Fin n) : Prop :=
  (a, b) ∈ H ∨ (b, a) ∈ H

def InducedP4 {n : ℕ} (H : Finset (Edge n)) (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Adj H a b ∧ Adj H b c ∧ Adj H c d ∧
      ¬ Adj H a c ∧ ¬ Adj H a d ∧ ¬ Adj H b d

def Cograph {n : ℕ} (H : Finset (Edge n)) : Prop :=
  H ⊆ edgeUniverse n ∧ ∀ a b c d, ¬ InducedP4 H a b c d

end SandwichUniqueness
-- END SHARED DEFINITIONS
