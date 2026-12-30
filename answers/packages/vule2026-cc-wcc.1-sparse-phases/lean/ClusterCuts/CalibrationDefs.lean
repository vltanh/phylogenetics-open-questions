module

public import ClusterCuts.NetDefs

@[expose] public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

def uniformChance {α : Type*} (Ω : Finset α) (event : α → Prop) : ℝ :=
  ((Ω.filter event).card : ℝ) / Ω.card

def rankValue {α : Type*} (Ω : Finset α) (f : α → ℝ) (x : α) : ℝ :=
  uniformChance Ω (fun y => f y ≤ f x)

def edgeRank {E : Type} (U : Finset E) (f : Finset E → ℝ) (G : Finset E) : ℝ :=
  rankValue (U.powersetCard G.card) f G

inductive Procedure where
  | retain
  | cc
  | wcc
  deriving DecidableEq

def cutDensity {V : Type} [DecidableEq V] (S : Finset V) (G : Finset (V × V))
    (A : Finset V) : ℝ :=
  cutWeight (weightGraph G) S A / ((A.card : ℝ) * (S \ A).card)

def proposedSides {V : Type} [DecidableEq V] (S : Finset V) (k : ℕ → ℝ)
    (G : Finset (V × V)) : Finset (Finset V) :=
  S.powerset.filter fun A =>
    ProperSide S A ∧ cutWeight (weightGraph G) S A ≤ max 0 (k S.card)

def splitScore {V : Type} [DecidableEq V] (S : Finset V) (k : ℕ → ℝ)
    (G : Finset (V × V)) : ℝ :=
  let sides := proposedSides S k G
  if h : sides.Nonempty then sides.inf' h (cutDensity S G) else 2

def calibratedRule {V : Type} [DecidableEq V] (S : Finset V) (U : Finset (V × V))
    (k : ℕ → ℝ) (δ : ℝ) (G : Finset (V × V)) : Procedure :=
  if edgeRank U (splitScore S k) G ≤ δ then
    if splitScore S k G = 0 then .cc
    else if splitScore S k G ≤ 1 then .wcc else .retain
  else .retain

def log10Rule (m : ℕ) (δ : ℝ) (G : Finset (Fin m × Fin m)) : Procedure :=
  calibratedRule univ (edgeUniverse (· < ·)) (fun s => Real.log s / Real.log 10) δ G

end ClusterCuts
