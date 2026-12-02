module

public import HiddenInvariants.Proof

@[expose] public section

namespace HiddenInvariantsChallenge

open HiddenInvariants

theorem pruning {e : ℕ} (parent : Parent e) (h : Ordered parent)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) :
    prune parent τ = direct parent τ ∧
      Degree e (direct parent τ) ∧ direct parent τ ≠ 0 ∧
      (direct parent τ).support.card ≤ Nat.choose (e + 3) 3 := by
  exact HiddenInvariants.pruning parent h τ

theorem coefficient_kernel {α : Type*} (P : α → ParamPoly) {e b : ℕ}
    (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) (hf : Degree b f) :
    image P f = 0 ↔
      ∀ row : Parameter →₀ ℕ, monDegree row = e * b → matrixProduct P f row = 0 := by
  exact HiddenInvariants.coefficient_kernel P hP f hf

theorem by_homogeneous_parts {α : Type*} (P : α → ParamPoly) {e : ℕ}
    (he : 0 < e) (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) :
    image P f = 0 ↔ ∀ b : ℕ, image P (degreePart b f) = 0 := by
  exact HiddenInvariants.by_homogeneous_parts P he hP f

theorem compressed_graph {α : Type*} (P : α → ParamPoly)
    (keep : Finset α) (c : α → keep → ℂ)
    (expand : ∀ i, image (fun j : keep => P j) (linearExpansion keep c i) = P i)
    (identity : ∀ j : keep, linearExpansion keep c j = MvPolynomial.X j) :
    RingHom.ker (image P) = compressedIdeal P keep c := by
  exact HiddenInvariants.compressed_graph P keep c expand identity

theorem examples :
    RingHom.ker (image cherryCoordinates) =
      Ideal.span {MvPolynomial.X (2 : Fin 4) - MvPolynomial.X (1 : Fin 4)} ∧
    RingHom.ker (image starCoordinates) = Ideal.span {hankelCubic} := by
  exact HiddenInvariants.examples

end HiddenInvariantsChallenge
