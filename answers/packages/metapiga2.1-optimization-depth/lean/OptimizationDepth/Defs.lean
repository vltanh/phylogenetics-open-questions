import Mathlib

open scoped BigOperators Classical
open Set

noncomputable section

namespace OptimizationDepth

def walk {V : Type} (adj : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => adj u v ∧ walk adj (v :: rest)

def endsIn {V : Type} (B : Set V) (tail : List V) : Prop :=
  ∃ v ∈ B, tail.getLast? = some v

def admissibleTail {V : Type} (adj : V → V → Prop) (s : V)
    (B : Set V) (tail : List V) : Prop :=
  (s :: tail).Nodup ∧ walk adj (s :: tail) ∧ endsIn B tail

def reachable {V : Type} (adj : V → V → Prop) (s : V) (B : Set V) : Prop :=
  ∃ tail, admissibleTail adj s B tail

def height {V : Type} (adj : V → V → Prop) (f : V → ℝ)
    (s : V) (B : Set V) : ℝ :=
  sSup {h | ∃ tail, admissibleTail adj s B tail ∧ ∀ v ∈ s :: tail, h ≤ f v}

def tailHeight {V : Type} (adj : V → V → Prop) (f : V → ℝ)
    (s : V) (B : Set V) : ℝ :=
  sSup {h | ∃ tail, admissibleTail adj s B tail ∧ ∀ v ∈ tail, h ≤ f v}

def depth {V : Type} (adj : V → V → Prop) (f : V → ℝ)
    (s : V) (B : Set V) : ℝ :=
  f s - height adj f s B

def existsAtHeight {V : Type} (adj : V → V → Prop) (f : V → ℝ)
    (s : V) (B : Set V) (h : ℝ) : Prop :=
  ∃ tail, admissibleTail adj s B tail ∧ ∀ v ∈ s :: tail, h ≤ f v

def projects {X V : Type} (joint : X → X → Prop) (adj : V → V → Prop)
    (forget : X → V) : Prop :=
  ∀ x y, joint x y → forget x = forget y ∨ adj (forget x) (forget y)

def stochastic {X : Type} [Fintype X] (Q : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ Q x y) ∧ ∀ x, ∑ y, Q x y = 1

def transition {X : Type} [Fintype X] (Q : X → X → ℝ)
    (f : X → ℝ) (β : ℝ) (x y : X) : ℝ :=
  if x = y then
    1 - ∑ z ∈ Finset.univ.erase x, Q x z * min 1 (Real.exp (β * (f z - f x)))
  else Q x y * min 1 (Real.exp (β * (f y - f x)))

def hit {X : Type} [Fintype X] (P : X → X → ℝ) (B : Set X) :
    ℕ → X → ℝ
  | 0, x => if x ∈ B then 1 else 0
  | m + 1, x => if x ∈ B then 1 else ∑ y, P x y * hit P B m y

def flux {X : Type} [Fintype X] (Q : X → X → ℝ) (A : Set X) : ℝ :=
  ∑ u, ∑ v, if u ∈ A ∧ v ∉ A then Q u v else 0

abbrev Tip := Fin 4
abbrev GridTopology := Fin 3
abbrev OptionIndex := Fin 2
abbrev Joint := GridTopology × OptionIndex
abbrev Edge := Fin 5
abbrev Pattern := Tip → Fin 4

def patterns : Fin 8 → Pattern :=
  ![![0,0,0,0], ![0,0,1,1], ![0,1,0,1], ![0,1,1,0],
    ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]

def counts : Fin 8 → ℕ := ![59,5,11,10,7,6,2,12]

def rates : OptionIndex → Edge → ℚ :=
  ![![1/100,35/100,10/100,2/100,4/100], ![10/100,1/100,7/100,2/100,10/100]]

def leafProbability (T : GridTopology) (j : OptionIndex) (x : Pattern) : ℚ :=
  (1/4 : ℚ) * ∑ a : Fin 4, ∑ b : Fin 4,
    (if a = b then 1 - rates j 4 else rates j 4 / 3) *
    ∏ i : Tip,
      let ancestor := if i.val = 0 ∨ i.val = T.val + 1 then a else b
      let p := rates j ⟨i.val, by omega⟩
      if x i = ancestor then 1 - p else p / 3

def likelihood (v : Joint) : ℚ :=
  ∏ i, leafProbability v.1 v.2 (patterns i) ^ counts i

def score (v : Joint) : ℝ := Real.log (likelihood v : ℝ)

def gridProfile (T : GridTopology) : ℝ := max (score (T,0)) (score (T,1))

def topoMove (s t : GridTopology) : Prop := s ≠ t

def carriedMove (x y : Joint) : Prop := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)

end OptimizationDepth
