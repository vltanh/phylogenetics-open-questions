module
public import MixedCompression.Saturated
public section

namespace MixedCompressionChallenge
open MixedCompression Module
variable {K X Y W ι : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup W] [Module K W]

theorem eliminate [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W) (faithful : Function.Injective F)
    (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y)
    (d : ℕ) (hd : d ≤ finrank K X) :
    ∃ (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι),
      finrank K U + d = finrank K X ∧ A.card + d = S.card ∧ A ⊆ S ∧
      ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y := by
  exact MixedCompression.eliminate F faithful g S realizes d hd

theorem residual (F : X →ₗ[K] Y →ₗ[K] W) (g : ι → Gate K X Y W)
    (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι)
    (res : ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y) :
    ∃ b : List (Gate K U Y W), Separated b ∧
      (∀ (u : U) y, F (u:X) y = evalList b u y) ∧ b.length ≤ 2*A.card ∧
      ((∀ i ∈ A, ((g i).restrict U H).proportional) → b.length ≤ A.card) := by
  exact MixedCompression.residual F g U H A res

theorem half_bound [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + 2*(finrank K X-M) ≤ 2*S.card := by
  exact MixedCompression.half_bound F faithful g S realizes M hM

theorem dimension_bound [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + 2 * finrank K X ≤ 2 * S.card + M := by
  exact MixedCompression.dimension_bound F faithful g S realizes M hM

theorem independent_exact (F : X →ₗ[K] Y →ₗ[K] W) (g : ι → Gate K X Y W)
    (U : Submodule K X) (H : Y →ₗ[K] X) (A : Finset ι)
    (res : ∀ (u : U) y, F ((u:X) + H y) y = circuit A g ((u:X) + H y) y)
    (ind : IndependentWeights A g) :
    ∃ b : List (Gate K U Y W), Separated b ∧
      (∀ (u : U) y, F (u:X) y = evalList b u y) ∧ b.length ≤ A.card := by
  exact MixedCompression.independent_exact F g U H A res ind

theorem one_row [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (nonzero : 1 ≤ finrank K X) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = 1 ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + (finrank K X-1) ≤ S.card := by
  exact MixedCompression.one_row F faithful g S realizes nonzero

theorem saturated_bound [FiniteDimensional K W] [FiniteDimensional K X] (F : X →ₗ[K] Y →ₗ[K] W)
    (faithful : Function.Injective F) (g : ι → Gate K X Y W) (S : Finset ι)
    (realizes : ∀ x y, F x y = circuit S g x y) (M : ℕ) (hM : M ≤ finrank K X)
    (wide : ∀ U : Submodule K X, finrank K U = M →
      S.card ≤ finrank K (outputSpan F U) + (finrank K X-M)) :
    ∃ (U : Submodule K X) (b : List (Gate K U Y W)),
      finrank K U = M ∧ Separated b ∧ (∀ (u : U) y, F (u:X) y = evalList b u y) ∧
      b.length + (finrank K X-M) ≤ S.card := by
  exact MixedCompression.saturated_bound F faithful g S realizes M hM wide

end MixedCompressionChallenge
