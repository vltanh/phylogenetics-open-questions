module

public import RateMoment.TripodDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

variable {I J : Type*} [Fintype I] [Fintype J]

def stepRate (n : ℕ) (δ : ℝ) (b : Bool) : ℝ :=
  (1 + δ*letter b) / n

def gridRate (δ : ℝ) (b : I → Bool) : ℝ :=
  ∑ i, stepRate (Fintype.card I) δ (b i)

def flat [DecidableEq I] (_b : I → Bool) : ℝ := (Fintype.card (I → Bool) : ℝ)⁻¹

def signWeight (n : ℕ) (δ t : ℝ) (b : Bool) : ℝ :=
  if b then Real.exp (-t * stepRate n δ false) else -Real.exp (-t * stepRate n δ true)

def signed (δ : ℝ) (v : I → ℝ) (b : I → Bool) : ℝ :=
  ∏ i, signWeight (Fintype.card I) δ (v i) (b i)

abbrev Axes (d : ℕ) (J : Type*) := Fin (d+1) ⊕ J

def omitNode [DecidableEq J] (d : ℕ) (v : J → ℝ) (j : J) : Axes d J → ℝ
  | .inl _ => 0
  | .inr i => if i = j then 0 else v i

def contrastWeight [DecidableEq J] (d : ℕ) (δ : ℝ) (v : J → ℝ) (j : J) :
    (Axes d J → Bool) → ℝ :=
  signed δ (omitNode d v j)

def response [DecidableEq J] (d : ℕ) (δ : ℝ) (v : J → ℝ) (j : J) : ℝ :=
  laplace (contrastWeight d δ v j) (gridRate δ) (v j)

def adjusted [DecidableEq J] (d : ℕ) (δ : ℝ) (u v : J → ℝ)
    (b : Axes d J → Bool) : ℝ :=
  flat b + ∑ j, (laplace (flat (I := Axes d J)) (gridRate δ) (u j) -
    laplace (flat (I := Axes d J)) (gridRate δ) (v j)) /
      response d δ v j * contrastWeight d δ v j b

end RateMoment
