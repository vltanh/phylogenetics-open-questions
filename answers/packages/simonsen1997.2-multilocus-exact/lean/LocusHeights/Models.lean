module

public import LocusHeights.Rows

@[expose] public section

namespace LocusHeights

noncomputable def diagonal {n : ℕ} (A : Fin n → Fin n → Poly) (rhs : Fin n → ℤ)
    (i : Fin n) (a b : ℝ) : ℝ :=
  ((matrixEval A a b)⁻¹).mulVec (fun j => (rhs j : ℝ)) i

noncomputable def pairDiagonal (r : ℝ) : ℝ := diagonal pairMatrix pairRhs 0 r 0

noncomputable def tripleDiagonal (a b : ℝ) : ℝ := diagonal jointMatrix jointRhs 0 a b

noncomputable def spatialDiagonal (a b : ℝ) : ℝ := diagonal spatialMatrix spatialRhs 0 a b

end LocusHeights
