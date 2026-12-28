module

public import RareRoute.Model

@[expose] public section

namespace RareRoute

open Finset Quartet
noncomputable section

def IsLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def hellingerSq {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x, (Real.sqrt (p x) - Real.sqrt (q x))^2

def pairRisk {X : Type*} [Fintype X] (p q : X → ℝ) (m : ℕ) : ℝ :=
  optimalRisk (fun w : Fin m → X => productMass p w) (fun w => productMass q w)

def empirical {X : Type*} [DecidableEq X] {m : ℕ} (w : Fin m → X) (x : X) : ℝ :=
  (∑ j, if w j = x then (1:ℝ) else 0) / m

def classError {X T : Type*} [Fintype X] [DecidableEq T]
    (p : X → ℝ) (t : T) {m : ℕ} (d : (Fin m → X) → T) : ℝ :=
  ∑ w, if d w = t then 0 else productMass p w

def Separated {X T Θ : Type*} [Fintype X] (P : Θ → X → ℝ) (label : Θ → T)
    (γ : ℝ) : Prop :=
  ∀ u v, label u ≠ label v → γ ≤ hellingerSq (P u) (P v)

def datingLeft (d : ℝ) : Fin 3 → ℝ := ![d,0,1-d]

def datingRight (d : ℝ) : Fin 3 → ℝ := ![0,d,1-d]

def cherryLeft (b d : ℝ) : Fin 3 → ℝ := ![b+d,b,1-2*b-d]

def cherryRight (b d : ℝ) : Fin 3 → ℝ := ![b,b+d,1-2*b-d]

def signal (e η : ℝ) : ℝ := (1-η)^2 * e^2 / (e+η)

end
end RareRoute
