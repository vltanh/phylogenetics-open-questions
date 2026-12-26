module

public import MarkovRegimes.Defs

public section

namespace MarkovRegimes

open scoped BigOperators

variable {r d m : ℕ}

theorem path_append (P : Model r d m) (h : Word d m) (w z : List (Fin d)) :
    path P h (w ++ z) = path P h w * path P (follow h w) z := by
  sorry

theorem continuation_mass (P : Model r d m) (h : Word d m) (u w : List (Fin d))
    (j : Fin r) :
    massAt P (List.ofFn h ++ u ++ w) j =
      Matrix.vecMul (fun i => massAt P (List.ofFn h ++ u) i) (path P (follow h u) w) j := by
  sorry

theorem rectangle_diagonal (P : Model r d m) (v : Word d m) (R : Rectangle v)
    (nonsingular : P.transition.det ≠ 0) (positive : ∀ h y i, 0 < P.emission h y i) :
    rectangleProduct P R = Matrix.diagonal (ratio P R) := by
  sorry

theorem normalized_diagonal_permutation (S : Square r) (δ δ' : Fin r → ℝ)
    (nonsingular : S.det ≠ 0) (separating : Function.Injective δ)
    (normalized : ∀ i, ∑ j, S i j = 1)
    (intertwine : Matrix.diagonal δ * S = S * Matrix.diagonal δ') :
    ∃ σ : Equiv.Perm (Fin r), (∀ i j, S i j = if i = σ j then 1 else 0) ∧
      ∀ j, δ' j = δ (σ j) := by
  sorry

theorem stochastic_column_scale (A : Square r) (b : Fin r → ℝ)
    (nonsingular : A.det ≠ 0)
    (rows : ∀ i, ∑ j, A i j = 1)
    (scaledRows : ∀ i, ∑ j, (A * Matrix.diagonal b) i j = 1) :
    b = 1 := by
  sorry

theorem context_destination (h destination : Word d m) :
    follow h (List.ofFn destination) = destination := by
  sorry

theorem block_factorizations (P : Model r d m) (h : Word d m) (y : Fin d) (k : ℕ) :
    firstBlock P h k = leftFactor P h k * rightFactor P h k ∧
      extendedBlock P h y k = leftFactor P h k * edge P h y * rightFactor P (advance h y) k := by
  sorry

theorem synchronize_contexts (A B : Square r) (S : Word d m → Square r)
    (nonsingular : A.det ≠ 0) (transport : ∀ h y, A * S (advance h y) = S h * B)
    (h v : Word d m) : S h = S v := by
  sorry

theorem compressed_edge (X U E V : Square r) (x : X.det ≠ 0) (u : U.det ≠ 0) :
    (X * U)⁻¹ * (X * E * V) = U⁻¹ * E * V := by
  sorry

theorem compressed_rectangle (L L' U V E F G H : Square r)
    (l : L.det ≠ 0) (l' : L'.det ≠ 0) (u : U.det ≠ 0) (v : V.det ≠ 0)
    (e : E.det ≠ 0) (g : G.det ≠ 0) :
    (L⁻¹ * E * U)⁻¹ * (L⁻¹ * F * V) * (L'⁻¹ * G * V)⁻¹ * (L'⁻¹ * H * U) =
      U⁻¹ * (E⁻¹ * F * G⁻¹ * H) * U := by
  sorry

end MarkovRegimes
