import Mathlib

open scoped BigOperators

namespace JointPrior

noncomputable section

def IsLaw {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def tv {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

def normalize {A : Type*} [Fintype A] (p : A → ℝ) (a : A) : ℝ :=
  p a / (∑ b, p b)

def update {S : Type*} [Fintype S] (p evidence : S → ℝ) : S → ℝ :=
  normalize (fun s => p s * evidence s)

def mix {S X : Type*} [Fintype S] (w : S → ℝ) (P : S → X → ℝ) (x : X) : ℝ :=
  ∑ s, w s * P s x

def productLaw {S J X : Type*} [Fintype J] (q : S → J → X → ℝ)
    (s : S) (x : J → X) : ℝ :=
  ∏ j, q s j (x j)

def positiveRegion {X : Type*} [Fintype X] (p q : X → ℝ) : Finset X :=
  open Classical in Finset.univ.filter (fun x => q x < p x)

def matchingContrast {S J X : Type*} [Fintype S] [Fintype X]
    (q : S → J → X → ℝ) (s : S) (j : {t : S // t ≠ s} → J) (x : J → X) : ℝ :=
  open Classical in
  ∏ t : {t : S // t ≠ s},
    (let A := positiveRegion (q s (j t)) (q t.1 (j t))
     (if x (j t) ∈ A then 1 else 0) - ∑ y ∈ A, q t.1 (j t) y)

def matchingProduct {S J X : Type*} [Fintype S] [Fintype X]
    (q : S → J → X → ℝ) (s : S) (j : {t : S // t ≠ s} → J) : ℝ :=
  open Classical in
  ∏ t : {t : S // t ≠ s}, tv (q s (j t)) (q t.1 (j t))

def overlapBound {S J X : Type*} [Fintype J] [Fintype S] [Fintype X]
    (q : S → J → X → ℝ) (s : S) : ℝ :=
  open Classical in
  ∑ t ∈ Finset.univ.erase s, ∏ j, ∑ x, Real.sqrt (q s j x * q t j x)

def trioLaw (matching : Fin 3) (p : ℝ) (x : Fin 3) : ℝ :=
  if x = matching then p else (1 - p) / 2

def measurement (x : Fin 3) : ℝ :=
  if x = 0 then 2 / 3 else 1 / 3

def trioConditional (matching : Fin 3) (p : ℝ) : Fin 3 → ℝ :=
  update (trioLaw matching p) measurement

def exampleMatch (s : Fin 4) : Fin 3 :=
  if s = 2 then 1 else if s = 3 then 2 else 0

def exampleProbability (s : Fin 4) : ℝ :=
  if s = 0 then 1 / 2 else 2 / 3

def exampleConditional (s : Fin 4) : Fin 3 → ℝ :=
  trioConditional (exampleMatch s) (exampleProbability s)

def exampleWeight0 (s : Fin 4) : ℝ :=
  (if s = 0 then 304 else if s = 1 then 50 else if s = 2 then 333 else 313) / 1000

def exampleWeight1 (s : Fin 4) : ℝ :=
  (if s = 0 then 196 else if s = 1 then 130 else if s = 2 then 347 else 327) / 1000

def exampleTopologyMass (w : Fin 4 → ℝ) (a : Fin 3) : ℝ :=
  ∑ s, if exampleMatch s = a then w s else 0

def exampleEvidence (s : Fin 4) : ℝ :=
  (∑ x, trioLaw (exampleMatch s) (exampleProbability s) x * measurement x) ^ 2

def examplePrior (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  normalize (fun s => w s / exampleEvidence s)

end

end JointPrior
