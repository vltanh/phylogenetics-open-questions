module

public import StarMoments.Defs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {ι : Type} [Fintype ι]

def pair (p f : ι → ℝ) := ∑ i, p i * f i
def unitRow (i : ι) (j : ι) : ℝ := if j = i then 1 else 0
def active (p : ι → ℝ) := Finset.univ.filter (fun i => 0 < p i)

def balanced (l : List (ι → ℝ)) (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ g ∈ l, pair p g = 0

def elementary (l : List (ι → ℝ)) (p : ι → ℝ) : Prop :=
  balanced l p ∧ ∀ q, balanced l q → active q ⊆ active p → q = p

def blend (g p q : ι → ℝ) (i : ι) :=
  (pair p g * q i - pair q g * p i) / (pair p g - pair q g)

def joinRows (g : ι → ℝ) (R : Finset (ι → ℝ)) :=
  R.filter (fun p => pair p g = 0) ∪
    (((R.filter (fun p => 0 < pair p g)) ×ˢ (R.filter (fun q => pair q g < 0))).image
      (fun a => blend g a.1 a.2))

def trim (R : Finset (ι → ℝ)) :=
  R.filter (fun p => ∀ q ∈ R, active q ⊆ active p → q = p)

def rows : List (ι → ℝ) → Finset (ι → ℝ)
  | [] => Finset.univ.image unitRow
  | g :: l => trim (joinRows g (rows l))

def passes (R : Finset (ι → ℝ)) (f : ι → ℝ) : Prop :=
  ∀ p ∈ R, 0 ≤ pair p f

def adjustable : List (ι → ℝ) → (ι → ℝ) → Prop
  | [], f => ∀ i, 0 ≤ f i
  | g :: l, f => ∃ t : ℝ, adjustable l (fun i => f i + t * g i)

def neighbors (l : List (ι → ℝ)) (a b : ι → ℝ) : Prop :=
  ∀ r ∈ rows l, active r ⊆ active a ∪ active b → r = a ∨ r = b

end StarMoments
