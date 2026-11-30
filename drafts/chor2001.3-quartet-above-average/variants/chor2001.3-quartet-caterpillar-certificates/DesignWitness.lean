module

public import SixCertificate

@[expose] public section

namespace CaterpillarProjection

open Finset

variable {T B : Type*} [Fintype T] [Nonempty T] [Fintype B]

/-- Double counting over blocks and their possible host trees. -/
theorem some_host (r : T → B → SixTree)
    (fraction : ∀ b, Fintype.card T ≤ 7 * ∑ t : T, (if (r t b).central then 1 else 0)) :
    ∃ t, Fintype.card B ≤ 7 * ∑ b : B, (if (r t b).central then 1 else 0) := by
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun b _ => fraction b)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at total
  have h : (∑ _t : T, Fintype.card B) ≤ ∑ t : T, 7 * ∑ b : B,
      (if (r t b).central then 1 else 0) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at total ⊢
    rw [Finset.sum_comm, Nat.mul_comm (Fintype.card T)]
    exact total
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨t, ht⟩

/-- A complete unit ballot per block, uniform caterpillar scores, and a simultaneous
host achieving at least m/3+m/105. The restriction table supplies the one-seventh
marginals. The incidence design identifies block ballots with a single complete system. -/
theorem design_witness (r : T → B → SixTree)
    (fraction : ∀ b, Fintype.card T ≤ 7 * ∑ t : T, (if (r t b).central then 1 else 0)) :
    ∃ (tree : T) (vote : B → Ballot), (∀ b, completeSixVote (vote b)) ∧
      (∀ orders : B → List ℕ, (∀ b, (orders b).Perm (List.range 6)) →
        (∑ b : B, catSixScore (vote b) (orders b)) = 5 * Fintype.card B) ∧
      36 * (15 * Fintype.card B) ≤ 105 * ∑ b : B, (r tree b).score (vote b) := by
  obtain ⟨t, ht⟩ := some_host r fraction
  choose vote choice using fun b => select_ballot (r t b)
  refine ⟨t,vote, fun _ => ballots_complete _, ?_, ?_⟩
  · intro orders valid
    simp [fun b => all_six_orders (vote b) (orders b) (valid b), Nat.mul_comm]
  · simp_rw [choice]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm _ 5]
    exact design_margin _ _ ht

end CaterpillarProjection
