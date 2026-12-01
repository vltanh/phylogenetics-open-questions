module
public import TripletGuarantees.Results
public section
namespace TripletGuaranteesChallenge
open Finset
open scoped Classical BigOperators
open TripletGuarantees

/-- Published full-input extremal relabelling theorem. -/
theorem full_extremal (k : ℕ) : tau k = sInf {z | ∃ n ≥ 3, z = fraction k n} := by
  exact TripletGuarantees.full_extremal k

/-- Theorem 1, recursive mobile groups lower bound. -/
theorem rail_lower (k : ℕ) (hk : 3 ≤ k) (b : ℝ) (hb : 0 < b) (small : k*b < 1) :
    rail k b ≤ tau k := by
  exact TripletGuarantees.rail_lower k hk b hb small

/-- Theorem 1, pair-peeling and full-set obstruction bounds. -/
theorem peel_upper (k : ℕ) (hk : 3 ≤ k) :
    tau k ≤ 1-max (peeled k) (1/(3*((k+2).choose 3 : ℝ))) := by
  exact TripletGuarantees.peel_upper k hk

/-- Theorem 1, sharp asymptotic order of the deficit. -/
theorem deficit_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      c/(k:ℝ) ≤ 1-tau k ∧ 1-tau k ≤ C/(k:ℝ) := by
  exact TripletGuarantees.deficit_order

/-- Theorem 2, finite exact generator recurrence. -/
theorem finite_recurrence (k n : ℕ) (hn : 3 ≤ n) :
    bonus k n = sSup ({v | ∃ a, 0 < a ∧ a < n ∧ v = bonus k a + bonus k (n-a)} ∪
      {v | ∃ g parts, isGenerator g k ∧ validParts g n parts ∧ v = localBonus g k parts}) := by
  exact TripletGuarantees.finite_recurrence k n hn

/-- Theorem 3 proof, endpoint inequality for the side partition. -/
theorem partition_endpoint (beta L w : ℝ) (b : 0 ≤ beta) (xs : List ℝ)
    (nonneg : ∀ x ∈ xs, 0 ≤ x) (sum : xs.sum = w) :
    (xs.map (fun x => beta*x^3-L*x^2/2)).sum ≤ max 0 (beta*w^3-L*w^2/2) := by
  exact TripletGuarantees.partition_endpoint beta L w b xs nonneg sum

/-- Theorem 3, generator mass maximization gives the exact guarantee. -/
theorem exact_limiting (k : ℕ) :
    IsGreatest (ratios k) ((tau k-1/3)/2) := by
  exact TripletGuarantees.exact_limiting k

/-- Theorem 3, quantitative finite extremal bracket. -/
theorem finite_bracket (k m : ℕ) (h : 3 ≤ m) :
    (((m:ℝ)-2)*fraction k m+1)/(m+1) ≤ tau k ∧ tau k ≤ fraction k m := by
  exact TripletGuarantees.finite_bracket k m h

/-- Theorem 3, algebraicity at every fixed level. -/
theorem algebraic (k : ℕ) : IsAlgebraic ℚ (tau k) := by
  exact TripletGuarantees.algebraic k

/-- Computed level-three interval following Theorem 3. -/
theorem level_three : 121/183 ≤ tau 3 ∧ tau 3 ≤ 497/660 := by
  exact TripletGuarantees.level_three

end TripletGuaranteesChallenge
