module
public import SplitDiversity.Exchange
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m : ℕ}

theorem support_line (f : ℕ → ℚ)
    (slopes : ∀ k l : ℕ, 1 ≤ k → l < n → k ≤ l → f (l+1) - f l ≤ f (k+1) - f k)
    (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) :
    ∃ c : ℚ, ∀ j, 1 ≤ j → j ≤ n → f j - c*j ≤ f k - c*k := by
  let cost := if k < n then f (k+1) - f k else f k - f (k-1)
  let v := fun j : ℕ => f j - cost*j
  have dn (j) (a : k ≤ j) (b : j < n) : v (j+1) ≤ v j := by
    have h : f (j+1) - f j ≤ cost := by
      rw [show cost = f (k+1)-f k by simp [cost,a.trans_lt b]]
      exact slopes k j hk b a
    unfold v
    push_cast
    linarith
  have up (j) (a : 1 ≤ j) (b : j < k) : v j ≤ v (j+1) := by
    have h : cost ≤ f (j+1) - f j := by
      unfold cost
      split
      next e => exact slopes j k a e b.le
      have z := slopes j (k-1) a (by omega) (by omega)
      rwa [Nat.sub_add_cancel hk] at z
    unfold v
    push_cast
    linarith
  refine ⟨cost,?_⟩
  intro j a b
  change v j ≤ v k
  rcases le_total k j with e|e
  · induction j, e using Nat.le_induction with
    | base => exact le_rfl
    | succ j ge ih => exact (dn j ge b).trans (ih (by omega) (by omega))
  have climb (i) (ge : j ≤ i) (bnd : i ≤ k) : v j ≤ v i := by
    induction i, ge using Nat.le_induction with
    | base => exact le_rfl
    | succ i ge ih => exact (ih (by omega)).trans (up i (by omega) bnd)
  exact climb k e le_rfl

theorem optimal_price (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (X : Finset (Fin n)) (ne : X.Nonempty)
    (best : ∀ Y, Y.card = X.card → score D w Y ≤ score D w X) :
    ∃ c : ℚ, ∀ Y : Finset (Fin n), Y.Nonempty →
      score D w Y - c*Y.card ≤ score D w X - c*X.card := by
  let family (k : ℕ) := powersetCard k (univ : Finset (Fin n))
  have attain (k) (b : k ≤ n) : ∃ S ∈ family k, ∀ T ∈ family k, score D w T ≤ score D w S := by
    apply exists_max_image
    obtain ⟨S,_,t,g⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin n))) (show (∅ : Finset (Fin n)).card ≤ k by simp)
      (show k ≤ (univ : Finset (Fin n)).card by simpa using b)
    exact ⟨S,mem_powersetCard.mpr ⟨t,g⟩⟩
  choose! S g p using attain
  let f (i : ℕ) := score D w (S i)
  have card (Y : Finset (Fin n)) : Y.card ≤ n := by simpa using card_le_univ Y
  have upper (Y : Finset (Fin n)) (_ : Y.Nonempty) : score D w Y ≤ f Y.card :=
    p _ (card Y) Y (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)
  have h := diminishing D w pos weak f upper
    (fun i _ b => ⟨_,(mem_powersetCard.mp (g i b)).2,rfl⟩)
  obtain ⟨c,u⟩ := support_line f h X.card (card_pos.mpr ne) (card X)
  have x : f X.card ≤ score D w X := best _ (mem_powersetCard.mp (g _ (card X))).2
  refine ⟨c,?_⟩
  intro Y y
  have := u Y.card (card_pos.mpr y) (card Y)
  linarith [upper Y y]

end SplitDiversity
