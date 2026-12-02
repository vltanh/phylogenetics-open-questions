module

public import HiddenInvariants.Model

@[expose] public section

namespace HiddenInvariants

/-- Theorem 1. Tree pruning equals the defining sum with four shared parameters. -/
theorem pruning {e : ℕ} (parent : Parent e) (h : Ordered parent)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) :
    prune parent τ = direct parent τ ∧
      Degree e (direct parent τ) ∧ direct parent τ ≠ 0 ∧
      (direct parent τ).support.card ≤ Nat.choose (e + 3) 3 := by
  -- Induct from children to parents, using disjointness of descendant vertex sets.
  sorry

/-- Theorem 2. The homogeneous kernel is the kernel of the coefficient matrix. -/
theorem coefficient_kernel {α : Type*} (P : α → ParamPoly) {e b : ℕ}
    (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) (hf : Degree b f) :
    image P f = 0 ↔
      ∀ row : Parameter →₀ ℕ, monDegree row = e * b → matrixProduct P f row = 0 := by
  -- Each product has target degree e * b, so other parameter coefficients vanish.
  sorry

/-- Theorem 2, whole-polynomial decomposition when the common degree is positive. -/
theorem by_homogeneous_parts {α : Type*} (P : α → ParamPoly) {e : ℕ}
    (he : 0 < e) (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) :
    image P f = 0 ↔ ∀ b : ℕ, image P (degreePart b f) = 0 := by
  -- Image supports arising from distinct source degrees are disjoint.
  sorry

/-- Theorem 3. Eliminating the shared parameters in the compressed graph gives the full ideal. -/
theorem compressed_graph {α : Type*} (P : α → ParamPoly)
    (keep : Finset α) (c : α → keep → ℂ)
    (expand : ∀ i, image (fun j : keep => P j) (linearExpansion keep c i) = P i)
    (identity : ∀ j : keep, linearExpansion keep c j = MvPolynomial.X j) :
    RingHom.ker (image P) = compressedIdeal P keep c := by
  -- Substitution gives the quotient by the discarded-coordinate relations.
  -- The graph of the remaining polynomial map gives the elimination ideal.
  sorry

/-- The hidden-root cherry and the four-leaf star after identifying equal counts. -/
theorem examples :
    RingHom.ker (image cherryCoordinates) =
      Ideal.span {MvPolynomial.X (2 : Fin 4) - MvPolynomial.X (1 : Fin 4)} ∧
    RingHom.ker (image starCoordinates) = Ideal.span {hankelCubic} := by
  -- Use the Gram Jacobian and the irreducible Hankel determinant, respectively.
  sorry

end HiddenInvariants
