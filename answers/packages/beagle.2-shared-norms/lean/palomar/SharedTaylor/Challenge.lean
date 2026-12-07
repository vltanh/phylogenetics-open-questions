module

public import SharedTaylor.Model

public section

namespace SharedTaylor

theorem column_majorant {n : ℕ} (A : Kernel n) (q : ℕ) (j : Fin (n + 1)) :
    columnNorm A q j ≤ envelope A q j := by
  sorry

theorem common_sign_exact {n : ℕ} (A : Kernel n)
    (h : (∀ i j, 0 ≤ A i j) ∨ (∀ i j, A i j ≤ 0)) (q : ℕ) (j : Fin (n + 1)) :
    columnNorm A q j = envelope A q j := by
  sorry

theorem nested_bounds {n : ℕ} (A : Kernel n) (seen more : Finset (Fin (n + 1)))
    (h : seen ⊆ more) (q : ℕ) :
    lower A seen q ≤ lower A more q ∧ lower A more q ≤ normPower A q ∧
      normPower A q ≤ upper A more q ∧ upper A more q ≤ upper A seen q := by
  sorry

theorem plans_bracket {available : Finset ℕ} {maxPass : ℕ} {theta : ℕ → ℝ}
    {time : ℝ} (ht : 0 ≤ time) {lo actual hi : ℕ → ℝ}
    (hlo : ∀ q, lo q ≤ actual q) (hhi : ∀ q, actual q ≤ hi q) (a b c : Plan)
    (ha : optimal available maxPass theta time lo a)
    (hb : optimal available maxPass theta time actual b)
    (hc : optimal available maxPass theta time hi c) :
    planLE a b ∧ planLE b c := by
  sorry

theorem plan_certificate {available : Finset ℕ} {maxPass : ℕ} {theta : ℕ → ℝ}
    {time : ℝ} (ht : 0 ≤ time) {lo actual hi : ℕ → ℝ}
    (hlo : ∀ q, lo q ≤ actual q) (hhi : ∀ q, actual q ≤ hi q) (plan : Plan)
    (hl : optimal available maxPass theta time lo plan)
    (hu : feasible available maxPass theta time hi plan) :
    optimal available maxPass theta time actual plan := by
  sorry

theorem blocking_probe {n : ℕ} (A : Kernel n) (seen : Finset (Fin (n + 1)))
    {available : Finset ℕ} {maxPass : ℕ} {theta : ℕ → ℝ} {time : ℝ}
    (ht : 0 ≤ time) (plan : Plan)
    (hl : feasible available maxPass theta time (lower A seen) plan)
    (hu : ¬feasible available maxPass theta time (upper A seen) plan) :
    ∃ q ∈ requiredPowers plan.passIndex, ∃ j,
      j ∉ seen ∧ q ≠ 1 ∧ envelope A q j = upper A seen q ∧
      ((plan.scaling : ℝ) * theta plan.degree) ^ q < time ^ q * envelope A q j := by
  sorry

theorem all_columns_exact {n : ℕ} (A : Kernel n) (q : ℕ) :
    lower A Finset.univ q = normPower A q ∧ upper A Finset.univ q = normPower A q := by
  sorry

end SharedTaylor
