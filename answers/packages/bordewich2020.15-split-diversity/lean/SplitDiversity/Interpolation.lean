module
public import SplitDiversity.Prices
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m : ℕ}

theorem price_interpolation (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (c : ℚ) (A B : Finset (Fin n)) (k : ℕ)
    (lo : B.Nonempty) (b : B.card ≤ k) (a : k ≤ A.card)
    (bestA : ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y - c*Y.card ≤ score D w A - c*A.card)
    (bestB : ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y - c*Y.card ≤ score D w B - c*B.card) :
    ∃ X : Finset (Fin n), X.card = k ∧
      ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y - c*Y.card ≤ score D w X - c*X.card := by
  have z := card_pos.mpr lo
  have ne : A.Nonempty := card_pos.mp (by omega)
  have step (j) (u : B.card ≤ j) (v : j ≤ A.card) :
      ∃ X : Finset (Fin n), X.card = j ∧
        ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y - c*Y.card ≤ score D w X - c*X.card := by
    induction j, u using Nat.le_induction with
    | base => exact ⟨B,rfl,bestB⟩
    | succ j ge ih =>
      obtain ⟨X,h,p⟩ := ih (by omega)
      obtain ⟨P,Q,g,t,_,_,le⟩ := exchange D w pos weak A X (card_pos.mp (by omega)) (by omega)
      have a1 := bestA P (card_pos.mp (by omega))
      have a2 := p A ne
      have cs : (P.card : ℚ) + (Q.card : ℚ) = (A.card : ℚ) + (X.card : ℚ) := by
        exact_mod_cast (show P.card+Q.card = A.card+X.card by omega)
      refine ⟨Q,by omega,?_⟩
      intro Y m
      linarith only [a1,a2,le,congrArg (fun x : ℚ => c*x) cs,bestA Y m]
  exact step k b a

end SplitDiversity
