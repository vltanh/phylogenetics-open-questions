module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace AdaptiveSurvey

open scoped BigOperators

def simplex {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a : A, p a = 1

noncomputable def lowerPoint {A I : Type} [Fintype I] [Nonempty I]
    (observations : I → A → ℝ) (a : A) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => observations i a)

noncomputable def radius {A : Type} [Fintype A] (low : A → ℝ) : ℝ :=
  1 - ∑ a : A, low a

noncomputable def localVertex {A : Type} [Fintype A]
    (low : A → ℝ) (j a : A) : ℝ := by
  classical
  exact low a + if a = j then radius low else 0

noncomputable def localMass {A : Type} [Fintype A]
    (low p : A → ℝ) (j : A) : ℝ := (p j - low j) / radius low

noncomputable def dotSquare {A : Type} [Fintype A] (p : A → ℝ) : ℝ :=
  ∑ a : A, (p a)^2

noncomputable def localJensen {A : Type} [Fintype A]
    (g : (A → ℝ) → ℝ) (low p : A → ℝ) : ℝ :=
  if radius low = 0 then g p
  else ∑ j : A, localMass low p j * g (localVertex low j)

noncomputable def pairSum (a b : ℕ × ℝ) : ℕ × ℝ := (a.1+b.1, a.2+b.2)

structure Cell where
  charge : ℕ
  cost : ℝ
  children : List ℕ

noncomputable def pruningOptions (cells : ℕ → Cell) : ℕ → ℕ → Set (ℕ × ℝ)
  | 0, node => {((cells node).charge, (cells node).cost)}
  | n + 1, node =>
    let stop : Set (ℕ × ℝ) := {((cells node).charge, (cells node).cost)}
    if (cells node).children.isEmpty then stop else
      stop ∪ ((cells node).children.map (pruningOptions cells n)).foldl
        (Set.image2 pairSum) ({(0, 0)} : Set (ℕ × ℝ))

def capped (budget : ℕ) (s : Set (ℕ × ℝ)) : Set (ℕ × ℝ) :=
  {x | x ∈ s ∧ x.1 ≤ budget}

noncomputable def budgetOptions (cells : ℕ → Cell) (budget : ℕ) : ℕ → ℕ → Set (ℕ × ℝ)
  | 0, node => capped budget ({((cells node).charge, (cells node).cost)})
  | n + 1, node =>
    let stop := capped budget ({((cells node).charge, (cells node).cost)})
    if (cells node).children.isEmpty then stop else
      stop ∪ ((cells node).children.map (budgetOptions cells budget n)).foldl
        (fun a b => capped budget (Set.image2 pairSum a b)) ({(0, 0)} : Set (ℕ × ℝ))

noncomputable def chordGap (g : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if a < b ∧ a ≤ x ∧ x ≤ b then
    ((b-x)*g a + (x-a)*g b) / (b-a) - g x
  else 0

noncomputable def intervalCost {I : Type} [Fintype I]
    (g : ℝ → ℝ) (p w : I → ℝ) (a b : ℝ) : ℝ :=
  ∑ i : I, w i * chordGap g a b (p i)

noncomputable def absoluteLoss (x : ℝ) : ℝ := |x - 1/2|

end AdaptiveSurvey
