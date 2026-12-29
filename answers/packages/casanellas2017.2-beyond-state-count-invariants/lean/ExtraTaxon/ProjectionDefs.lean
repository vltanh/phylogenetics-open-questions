module

public import ExtraTaxon.ModelDefs

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {I : Type} [Fintype I]

def pairing (u : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, u i * v i
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp [Finset.mul_sum,mul_left_comm]

/-- Remove the component along u, taking division by zero to be zero. -/
def reject (u : I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x := x - (pairing u x / pairing u u) • u
  map_add' := by intros; rw [map_add,add_div,add_smul,add_sub_add_comm]
  map_smul' := by
    intro c x
    rw [map_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul]
    rfl

def sweep : List (I → ℝ) → ((I → ℝ) →ₗ[ℝ] (I → ℝ))
  | [] => LinearMap.id
  | q :: tail =>
    let R := sweep tail
    (reject (R q)).comp R

def unitPoint (i : I) : I → ℝ := fun j => if j = i then 1 else 0

def permute {J : Type} (e : I ≃ J) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x := x ∘ e.symm
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable {X Y S T : Type} [Fintype X] [Fintype S]

def columns (X : Type) [Fintype X] (π : S → ℝ) : List ((X → S) → ℝ) :=
  Finset.univ.toList.map (law (X := X) π)

def equations (X : Type) [Fintype X] (π : S → ℝ) :
    ((X → S) → ℝ) →ₗ[ℝ] ((X → S) → ℝ) :=
  sweep (columns X π)

def entry (π : S → ℝ) (χ ψ : X → S) : ℝ :=
  equations X π (unitPoint ψ) χ

def fitted (π : S → ℝ) (u : (X → S) → ℝ) := u - equations X π u

def frequencyTable (χ ψ : X → S) (s t : S) : ℕ :=
  Fintype.card {i : X // χ i = s ∧ ψ i = t}

abbrev movePartition (e : X ≃ Y) (P : Setoid X) := Setoid.comap e.symm P

def patternPerm (e : X ≃ Y) (g : S ≃ T) : (X → S) ≃ (Y → T) := e.arrowCongr g

end ExtraTaxon
