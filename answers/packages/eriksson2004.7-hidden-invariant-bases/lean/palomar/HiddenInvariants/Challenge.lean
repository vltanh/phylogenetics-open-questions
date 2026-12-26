module

public import HiddenInvariants.Model

set_option autoImplicit false

public section

namespace HiddenInvariants

open scoped BigOperators
open MvPolynomial

theorem coefficient_kernel {α : Type*} (P : α → ParamPoly) {e b : ℕ}
    (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) (hf : Degree b f) :
    image P f = 0 ↔
      ∀ row : Parameter →₀ ℕ, monDegree row = e * b → matrixProduct P f row = 0 := by
  sorry

theorem by_homogeneous_parts {α : Type*} (P : α → ParamPoly) {e : ℕ}
    (he : 0 < e) (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) :
    image P f = 0 ↔ ∀ b : ℕ, image P (degreePart b f) = 0 := by
  sorry

theorem compressed_graph {α : Type*} (P : α → ParamPoly)
    (keep : Finset α) (c : α → keep → ℂ)
    (expand : ∀ i, image (fun j : keep => P j) (linearExpansion keep c i) = P i)
    (_identity : ∀ j : keep, linearExpansion keep c j = X j) :
    RingHom.ker (image P) = compressedIdeal P keep c := by
  sorry

theorem examples_vanish :
    image cherryCoordinates (X (2 : Fin 4) - X (1 : Fin 4)) = 0 ∧
      image starCoordinates hankelCubic = 0 := by
  sorry

theorem direct_homogeneous {e : ℕ} (parent : Parent e)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) : Degree e (direct parent τ) := by
  sorry

theorem direct_support_bound {e : ℕ} (parent : Parent e)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) :
    (direct parent τ).support.card ≤ Nat.choose (e + 3) 3 := by
  sorry

theorem direct_ne_zero {e : ℕ} (parent : Parent e)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) : direct parent τ ≠ 0 := by
  sorry

theorem independent_child_sums {V : Type*} [Fintype V] [DecidableEq V] (child : V → Fin 2 → ParamPoly) :
    (∏ v, ∑ i, child v i) = ∑ σ : V → Fin 2, ∏ v, child v (σ v) := by
  sorry

end HiddenInvariants
