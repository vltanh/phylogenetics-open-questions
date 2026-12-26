module

public import UpperFacets.Coordinates

@[expose] public section
noncomputable section
namespace UpperFacetsChallenge
open UpperFacets
open scoped BigOperators

theorem point_affine_normal_certificate (n : ℕ) (A : Coeff (Labels n))
    (hs : Symmetric A) :
    (∃ c : ℝ, ∀ w : Witness n, objective A (point w) = c) ↔ NormalForm n A := by
  exact UpperFacets.point_affine_normal_certificate n A hs

theorem normal_unique {α : Type} [DecidableEq α]
    (e : Fin 5 → α) (he : Function.Injective e) (f : α → ℝ) (t : ℝ)
    (h : ∀ i j, i ≠ j → f i + f j + t * special (e 0) (e 1) i j = 0) :
    (∀ i, f i = 0) ∧ t = 0 := by
  exact UpperFacets.normal_unique e he f t h

theorem normal_value {n : ℕ} (A : Coeff (Labels n)) (f : Labels n → ℝ) (t : ℝ)
    (h : ∀ i j, i ≠ j → A i j = f i + f j +
      t * special (anchor n 0) (anchor n 1) i j) (w : Witness n) :
    eval w A = (2 * ∑ i, f i) + t := by
  exact UpperFacets.normal_value A f t h w

theorem objective_expand {α : Type} [Fintype α] [DecidableEq α]
    (p : α) (A : Coeff (Option α)) (y : Coeff α)
    (hA : Symmetric A) (hy : Symmetric y) (hd : ∀ i, y i i = 0) :
    objective A (expand p y) = A none (some p) + objective (pull p A) y := by
  exact UpperFacets.objective_expand p A y hA hy hd

theorem four_label_flat (A B C D E F : ℝ)
    (h₁ : A / 2 + F = B / 2 + E) (h₂ : A / 2 + F = D / 2 + C)
    (h₃ : A / 2 + F = B + E / 2) (h₄ : A / 2 + F = D + C / 2)
    (h₅ : A + F / 2 = B / 2 + E) (h₆ : A + F / 2 = D + C / 2) :
    A = B ∧ A = C ∧ A = D ∧ A = E ∧ A = F := by
  exact UpperFacets.four_label_flat A B C D E F h₁ h₂ h₃ h₄ h₅ h₆

theorem expand_preserves_distinguished {α : Type} [DecidableEq α]
    (a b p : α) (hp : p ≠ a ∧ p ≠ b) (y : Coeff α) :
    expand p y (some a) (some b) = y a b := by
  exact UpperFacets.expand_preserves_distinguished a b p hp y

end UpperFacetsChallenge
