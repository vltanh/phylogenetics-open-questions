import Mathlib

/-!
Finite population definitions.  All probabilities are real weights on finite spaces.
The selector sees `z`, while two reserved observations `x,y` are generated independently
conditional on the latent class.  No independence between different candidate records
is asserted here.
-/

namespace HoldoutCalibration

open scoped BigOperators

def IsLaw {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ (∑ x, P x) = 1

def eventMass {α : Type*} (E : Finset α) (P : α → ℝ) : ℝ :=
  ∑ x ∈ E, P x

def wordMass {α : Type*} (P : α → ℝ) (w : List α) : ℝ := (w.map P).prod

def keptMass {ζ : Type*} [Fintype ζ] (π : ℝ) (H keep : ζ → ℝ) : ℝ :=
  π * ∑ z, keep z * H z

def candidateMass {ζ α : Type*} (π : ℝ) (H B : ζ → ℝ)
    (P Q : α → ℝ) (z : ζ) (x y : α) : ℝ :=
  π * H z * P x * P y + (1 - π) * B z * Q x * Q y

def acceptedMass {ζ α : Type*} [Fintype ζ] (π : ℝ) (H B keep : ζ → ℝ)
    (P Q : α → ℝ) (x y : α) : ℝ :=
  ∑ z, keep z * candidateMass π H B P Q z x y

noncomputable def selectedJoint {ζ α : Type*} [Fintype ζ] (π : ℝ) (H B keep : ζ → ℝ)
    (P Q : α → ℝ) (x y : α) : ℝ :=
  acceptedMass π H B keep P Q x y /
    (keptMass π H keep + keptMass (1 - π) B keep)

noncomputable def joint {α : Type*} (h b : ℝ) (P Q : α → ℝ) (x y : α) : ℝ :=
  (h * P x * P y + b * Q x * Q y) / (h + b)

noncomputable def marginal (h b p q : ℝ) : ℝ := (h * p + b * q) / (h + b)

noncomputable def cross (h b p r q s : ℝ) : ℝ :=
  (h * p * r + b * q * s) / (h + b)

noncomputable def recover (mx ma c qa : ℝ) : ℝ := (c - qa * mx) / (ma - qa)

noncomputable def recoverWeight (ma ca qa : ℝ) : ℝ :=
  (ma - qa)^2 / (ca - 2 * qa * ma + qa^2)

def productBackground {α β : Type*} (μ : α → ℝ) (ν : β → ℝ) (x : α × β) : ℝ :=
  μ x.1 * ν x.2

def tableRow {α β : Type*} [Fintype β] (P : α × β → ℝ) (a : α) : ℝ :=
  ∑ b, P (a, b)

def tableCol {α β : Type*} [Fintype α] (P : α × β → ℝ) (b : β) : ℝ :=
  ∑ a, P (a, b)

noncomputable def observedTable {α β : Type*} (h b : ℝ) (P Q : α × β → ℝ) (x : α × β) : ℝ :=
  marginal h b (P x) (Q x)

def inferredProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : α × β → ℝ) (x : α × β) : ℝ :=
  tableRow M x.1 * tableCol M x.2

abbrev DNA := Fin 4

noncomputable def dnaPairLaw (p : ℝ) (x : DNA × DNA) : ℝ :=
  if x.1 = x.2 then p / 4 else (1 - p) / 12

def matchPairs : Finset (DNA × DNA) :=
  Finset.univ.filter (fun x => x.1 = x.2)

def bernoulliWeight (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

noncomputable def leakedMass (x y : Bool) : ℝ :=
  if x = y then bernoulliWeight (1/2) x * bernoulliWeight (1/2) y else 0

noncomputable def leakedTotal : ℝ := ∑ x : Bool, ∑ y : Bool, leakedMass x y

noncomputable def leakedFirst : ℝ := (∑ y : Bool, leakedMass true y) / leakedTotal

noncomputable def leakedSecond : ℝ := (∑ x : Bool, leakedMass x true) / leakedTotal

noncomputable def leakedBoth : ℝ := leakedMass true true / leakedTotal

end HoldoutCalibration
