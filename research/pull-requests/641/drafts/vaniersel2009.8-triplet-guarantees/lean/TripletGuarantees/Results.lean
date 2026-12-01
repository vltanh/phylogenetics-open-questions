module
public import TripletGuarantees.Defs
public section
namespace TripletGuarantees
open Finset
open scoped Classical BigOperators

theorem full_extremal (k : ℕ) : tau k = sInf {z | ∃ n ≥ 3, z = fraction k n} := by
  sorry

theorem rail_lower (k : ℕ) (hk : 3 ≤ k) (b : ℝ) (hb : 0 < b) (small : k*b < 1) :
    rail k b ≤ tau k := by
  sorry

theorem peel_upper (k : ℕ) (hk : 3 ≤ k) :
    tau k ≤ 1-max (peeled k) (1/(3*((k+2).choose 3 : ℝ))) := by
  sorry

theorem deficit_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      c/(k:ℝ) ≤ 1-tau k ∧ 1-tau k ≤ C/(k:ℝ) := by
  sorry

theorem finite_recurrence (k n : ℕ) (hn : 3 ≤ n) :
    bonus k n = sSup ({v | ∃ a, 0 < a ∧ a < n ∧ v = bonus k a + bonus k (n-a)} ∪
      {v | ∃ g parts, isGenerator g k ∧ validParts g n parts ∧ v = localBonus g k parts}) := by
  sorry

theorem partition_endpoint (beta L w : ℝ) (b : 0 ≤ beta) (xs : List ℝ)
    (nonneg : ∀ x ∈ xs, 0 ≤ x) (sum : xs.sum = w) :
    (xs.map (fun x => beta*x^3-L*x^2/2)).sum ≤ max 0 (beta*w^3-L*w^2/2) := by
  sorry

theorem exact_limiting (k : ℕ) :
    IsGreatest (ratios k) ((tau k-1/3)/2) := by
  sorry

theorem finite_bracket (k m : ℕ) (h : 3 ≤ m) :
    (((m:ℝ)-2)*fraction k m+1)/(m+1) ≤ tau k ∧ tau k ≤ fraction k m := by
  sorry

theorem algebraic (k : ℕ) : IsAlgebraic ℚ (tau k) := by
  sorry

theorem level_three : 121/183 ≤ tau 3 ∧ tau 3 ≤ 497/660 := by
  sorry

end TripletGuarantees
