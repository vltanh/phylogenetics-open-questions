module

public import Mathlib

public section

namespace ProfileWeights

open scoped BigOperators

variable {A I R P O : Type*}

noncomputable def aiccPenalty (n d : ℝ) : ℝ :=
  2 * d + 2 * d * (d + 1) / (n - d - 1)

noncomputable def aicc (n d value : ℝ) : ℝ :=
  -2 * value + aiccPenalty n d

noncomputable def bic (n d value : ℝ) : ℝ :=
  -2 * value + d * Real.log n

noncomputable def lrGain (fixed free : ℝ) : ℝ :=
  2 * (free - fixed)

abbrev Weight (I : Type*) := I → ℝ

def Simplex [Fintype I] (w : Weight I) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

abbrev Profiles (I A : Type*) := I → A → ℝ

abbrev StatePair (A : Type*) [LT A] :=
  {ab : A × A // ab.1 < ab.2}

noncomputable def equalInput [DecidableEq A] (π : A → ℝ) (s : ℝ) :
    Matrix A A ℝ :=
  fun a b => s * (if a = b then 1 else 0) + (1 - s) * π b

noncomputable def pairJoint [Fintype I] [Fintype R] [DecidableEq A]
    (π : Profiles I A) (w : Weight I) (rateMass survival : R → ℝ) :
    Matrix A A ℝ :=
  fun a b => ∑ i, w i * (∑ j, rateMass j * π i a * equalInput (π i) (survival j) a b)

noncomputable def refresh [Fintype R] (rateMass survival : R → ℝ) : ℝ :=
  ∑ j, rateMass j * (1 - survival j)

noncomputable def productMatrix [LT A] (π : Profiles I A) :
    Matrix (StatePair A) I ℝ :=
  fun pair i => π i pair.val.1 * π i pair.val.2

noncomputable def offDiagonal [LT A] (J : Matrix A A ℝ) (pair : StatePair A) : ℝ :=
  J pair.val.1 pair.val.2 + J pair.val.2 pair.val.1

noncomputable def normalizeMass [Fintype I] (v : Weight I) : Weight I :=
  fun i => v i / ∑ j, v j

noncomputable def stateMass [Fintype I] [LT A] (π : Profiles I A) (w : Weight I) :
    StatePair A → ℝ :=
  (productMatrix π).mulVec w

noncomputable def categoryMass (p : ℝ) (ρ : O → ℝ) : Option O → ℝ
  | none => 1 - p
  | some o => p * ρ o

noncomputable def observedMismatch [Fintype P] (sites : P → Option O) : Finset P := by
  classical
  exact Finset.univ.filter (fun i => (sites i).isSome = true)

noncomputable def upperTail [Fintype O] (ρ : O → ℝ) (score : O → ℝ) (x : O) :
    ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y => score x ≤ score y), ρ y

noncomputable def mixProfiles [Fintype I] (profile : Profiles I A) (w : Weight I) : A → ℝ :=
  fun a => ∑ i, w i * profile i a

noncomputable def atNull [Fintype I] (profile : Profiles I A) (q₀ : A → ℝ)
    (coeff : Weight I) : A → ℝ :=
  fun a => ∑ i, coeff i * (profile i a - q₀ a)

noncomputable def aggregate [Fintype I] [DecidableEq P] (group : I → P)
    (v : Weight I) : Weight P :=
  fun p => ∑ i, if group i = p then v i else 0

noncomputable def boundaryPower [Fintype I] (w beta : Weight I) : ℝ := by
  classical
  exact ((∑ i : I, if 0 < w i then 1 else beta i) - 1) / 2

noncomputable def bicCenter (d : ℝ) (n : ℕ) (signal : ℕ → ℝ) : ℝ :=
  (signal n - d * Real.log n) / (2 * Real.sqrt (signal n))

noncomputable def centeredGain (n : ℕ) (D signal : ℕ → ℝ) : ℝ :=
  (D n - signal n) / (2 * Real.sqrt (signal n))

end ProfileWeights
