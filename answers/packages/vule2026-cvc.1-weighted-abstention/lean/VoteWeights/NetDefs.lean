module

public import VoteWeights.Defs

@[expose] public noncomputable section

namespace VoteWeights

open Finset Filter
open scoped Classical

abbrev Vert (m : ℕ) := Fin 2 × Fin m
abbrev Link (m : ℕ) := Vert m × Vert m

def block (m : ℕ) (i : Fin 2) : Finset (Vert m) := univ.filter fun x => x.1 = i

def pool {m r : ℕ} (f : Fin m → Option (Fin r)) : Finset (Link m) :=
  univ.filter fun e =>
    (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)) ∧ permitted f e.1 e.2

def edgeProb (m : ℕ) (a b : ℝ) (e : Link m) : ℝ :=
  if e.1.1 = e.2.1 then a * Real.log (m : ℝ) / m else b * Real.log (m : ℝ) / (m : ℝ)^2

def crosses {X : Type} [DecidableEq X] (S A : Finset X) (e : X × X) : Prop :=
  (e.1 ∈ A ∧ e.2 ∈ S \ A) ∨ (e.2 ∈ A ∧ e.1 ∈ S \ A)

def cutPool {m r : ℕ} (f : Fin m → Option (Fin r)) (S A : Finset (Vert m)) :=
  (pool f).filter (crosses S A)

def graphMass {E : Type} [DecidableEq E] (U : Finset E) (p : E → ℝ) (G : Finset E) : ℝ :=
  (∏ e ∈ G, p e) * (∏ e ∈ U \ G, (1 - p e))

def chance {E : Type} [DecidableEq E] (U : Finset E) (p : E → ℝ) (ev : Finset E → Prop) : ℝ :=
  ∑ G ∈ U.powerset.filter ev, graphMass U p G

def binMass (n : ℕ) (p : ℝ) (i : ℕ) : ℝ := (n.choose i : ℝ) * p^i * (1-p)^(n-i)

def binTail (n : ℕ) (p t : ℝ) : ℝ :=
  ∑ i ∈ (range (n+1)).filter (fun (i : ℕ) => (i : ℝ) ≤ t), binMass n p i

end VoteWeights
