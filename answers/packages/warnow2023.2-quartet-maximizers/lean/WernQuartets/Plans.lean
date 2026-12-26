module
public import WernQuartets.Placements
public import WernQuartets.Completion
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets

theorem completable_plan_count {n s : ℕ} (S : Scaffold n s) :
    Set.ncard {plan : (c : Fin S.count) → Placement (S.size c) |
      ∀ i, ∃ cut : Fin (S.size i), placementProfile (plan i) = edgeDeletedCycleProfile cut} =
    ∏ i : Fin S.count, (if S.size i = 6 then 4 else 3) := by
  let good (i : Fin S.count) (p : Placement (S.size i)) :=
    ∃ cut : Fin (S.size i), placementProfile p = edgeDeletedCycleProfile cut
  rw [← Nat.card_coe_set_eq]
  refine Eq.trans (Nat.card_congr (Equiv.subtypePiEquivPi (p := good))) ?_
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact (Nat.card_coe_set_eq {p | good i p}).trans (completion_count (S.large i))

theorem completion_ratio {n s : ℕ} (S : Scaffold n s) :
    let count := Set.ncard {plan : (c : Fin S.count) → Placement (S.size c) |
      ∀ i, ∃ cut : Fin (S.size i), placementProfile (plan i) = edgeDeletedCycleProfile cut}
    let total := Nat.card ((c : Fin S.count) → Placement (S.size c))
    (count : ℚ) / total =
      (∏ i : Fin S.count, ((if S.size i = 6 then 4 else 3 : ℕ) : ℚ) /
        (Nat.choose (S.size i-1) 2 - 1 : ℕ)) ∧
    (count : ℚ) / total ≤ (4/9 : ℚ)^S.count := by
  dsimp only
  rw [completable_plan_count S,plan_count S]
  constructor
  · rw [Nat.cast_prod,Nat.cast_prod,Finset.prod_div_distrib]
  · have small : (∏ i : Fin S.count, (if S.size i = 6 then 4 else 3 : ℕ)) ≤ 4 ^ S.count := by
      calc
        _ ≤ ∏ _i : Fin S.count, (4 : ℕ) := Finset.prod_le_prod fun _ _ => by split <;> decide
        _ = _ := by simp
    have large : 9 ^ S.count ≤ ∏ i : Fin S.count, (Nat.choose (S.size i-1) 2 - 1) := by
      calc
        _ = ∏ _i : Fin S.count, (9 : ℕ) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod
          intro i _
          have h : 10 ≤ Nat.choose (S.size i-1) 2 :=
            Nat.choose_le_choose 2 (show 5 ≤ S.size i - 1 by have := S.large i; omega)
          omega
    rw [div_pow]
    exact div_le_div₀ (by positivity) (by exact_mod_cast small) (by positivity)
      (by exact_mod_cast large)

end WernQuartets
