import Mathlib

/-! Shared definitions. Reviewed draft; no Lean compiler was run. -/
open scoped BigOperators
noncomputable section

namespace AkutsuPseudocount

/-- The normalized relative-entropy generator, including `klAtom 0 = 1`. -/
def klAtom (u : ℝ) : ℝ := u * Real.log u - u + 1

/-- Sharp universal retention factor for background dilution. -/
def dilutionCoeff (eps : ℝ) : ℝ := 1 - eps + eps * Real.log eps

/-- Generalized relative entropy. On normalized probability vectors this is KL. -/
def relativeEntropy {A : Type*} [Fintype A] (q p : A → ℝ) : ℝ :=
  ∑ a, q a * klAtom (p a / q a)

/-- Add a fraction `eps` of the background to a column. -/
def smooth {A : Type*} (eps : ℝ) (q p : A → ℝ) : A → ℝ :=
  fun a => (1 - eps) * p a + eps * q a

/-- A matrix of empirical letter frequencies. -/
abbrev Profile (J A : Type*) := J → A → ℝ

def NonnegativeProfile {J A : Type*} (p : Profile J A) : Prop :=
  ∀ j a, 0 ≤ p j a

/-- Average information content, in natural logarithm units. -/
def information {J A : Type*} [Fintype J] [Fintype A]
    (q : A → ℝ) (p : Profile J A) : ℝ :=
  (Fintype.card J : ℝ)⁻¹ * ∑ j, relativeEntropy q (p j)

def smoothProfile {J A : Type*} (eps : ℝ) (q : A → ℝ)
    (p : Profile J A) : Profile J A := fun j => smooth eps q (p j)

def smoothedInformation {J A : Type*} [Fintype J] [Fintype A]
    (eps : ℝ) (q : A → ℝ) (p : Profile J A) : ℝ :=
  information q (smoothProfile eps q p)

/-- Uniform average in a real vector space. -/
def average {C V : Type*} [Fintype C] [AddCommGroup V] [Module ℝ V]
    (v : C → V) : V := (Fintype.card C : ℝ)⁻¹ • ∑ c, v c

/-- Actual ungapped local-alignment input; every option is a valid substring start. -/
structure LocalInstance (R A : Type*) where
  width : ℕ
  width_pos : 0 < width
  length : R → ℕ
  letters : (i : R) → Fin (length i) → A
  fits : ∀ i, width ≤ length i

def LocalInstance.Start {R A : Type*} (I : LocalInstance R A) (i : R) :=
  Fin (I.length i - I.width + 1)

abbrev LocalInstance.Choice {R A : Type*} (I : LocalInstance R A) :=
  (i : R) → I.Start i

def LocalInstance.at {R A : Type*} (I : LocalInstance R A) (i : R)
    (s : I.Start i) (j : Fin I.width) : A :=
  I.letters i ⟨s.val + j.val, by have := I.fits i; have := s.isLt; have := j.isLt; omega⟩

def LocalInstance.rowProfile {R A : Type*} [DecidableEq A]
    (I : LocalInstance R A) (i : R) (s : I.Start i) : Profile (Fin I.width) A :=
  fun j a => if I.at i s j = a then 1 else 0

def LocalInstance.profile {R A : Type*} [Fintype R] [DecidableEq A]
    (I : LocalInstance R A) (x : I.Choice) : Profile (Fin I.width) A :=
  average (fun i => I.rowProfile i (x i))

/-- Copies are independent input rows; the definition imposes no common-start constraint. -/
def LocalInstance.replicate {R A : Type*} (I : LocalInstance R A) (C : Type*) :
    LocalInstance (R × C) A where
  width := I.width
  width_pos := I.width_pos
  length := fun ic => I.length ic.1
  letters := fun ic => I.letters ic.1
  fits := fun ic => I.fits ic.1

/-- Explicitly choose the same valid substring in every copy of one original row. -/
def LocalInstance.liftChoice {R A C : Type*} (I : LocalInstance R A)
    (x : I.Choice) : (I.replicate C).Choice := fun ic => x ic.1

/-- Pseudocount mass `alpha` among `N` observed rows. -/
def dilution (alpha : ℝ) (N : ℕ) : ℝ := alpha / (N + alpha)

end AkutsuPseudocount
end
