module

public import EditRadius.Powers
public import EditRadius.Independent

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 29** (`lem:joint`). Slot data of the stated sizes admit a weight law with bounded mass and bounded penalties. -/
theorem node_law {q : ℕ} (U A : Fin q → Word) (D E r : ℕ) (hf : fits U A D E r) :
    rule U A D E r (weight U A D E r) ∧
    ∀ c, penalty (gapFee U A E) c ≤ maxFee D E r := by
  obtain ⟨hD, hq, h⟩ := hf
  have len (i : Fin q) : (A i).length ≤ (U i).length * E :=
    (Nat.le_add_right _ r).trans ((h i).2.2.trans (Nat.le_mul_of_pos_left _ (h i).1))
  constructor
  · have ex : ∃ w, rule U A D E r w := by
      choose w hw hm using fun i => power_weights (A i) (U i) E (h i).1 (len i)
      obtain ⟨mass_eq, law⟩ := joint_weights (jump U E) (gapFee U A E) w hw
      refine ⟨jointMass w, law, ?_⟩
      rw [mass_eq]
      calc
        _ ≤ (2*D^2*(E+1)^2)^(univ : Finset (Fin q)).card := by
          apply prod_le_pow_card
          intro i _
          exact (hm i).trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h i).2.1 _)))
        _ ≤ maxMass D E r := by
          rw [card_univ, Fintype.card_fin, maxMass]
          exact Nat.pow_le_pow_right (by positivity) hq
    rw [weight, dite_eq_left ex]
    exact ex.choose_spec
  · intro c
    unfold penalty
    calc
      _ ≤ ∑ _ : Fin q, D*E := by
        refine sum_le_sum fun i _ => (lev_max (A i) (copies (U i) (c i).val)).trans ?_
        refine max_le ((len i).trans (Nat.mul_le_mul_right _ (h i).2.1)) ?_
        have hlen : (copies (U i) (c i).val).length = (U i).length * (c i).val := by
          simp [copies, Nat.mul_comm]
        rw [hlen]
        exact Nat.mul_le_mul (h i).2.1 (Nat.le_of_lt_succ (c i).isLt)
      _ = q*D*E := by simp [Nat.mul_assoc]
      _ ≤ maxFee D E r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)

end EditRadius
