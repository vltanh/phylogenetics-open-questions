module
public import TripletGuarantees.Results
public section
namespace TripletGuaranteesChallenge
open Finset
open scoped Classical BigOperators
open TripletGuarantees

theorem partition_endpoint (beta L w : ℝ) (b : 0 ≤ beta) (xs : List ℝ)
    (nonneg : ∀ x ∈ xs, 0 ≤ x) (sum : xs.sum = w) :
    (xs.map (fun x => beta*x^3-L*x^2/2)).sum ≤ max 0 (beta*w^3-L*w^2/2) :=
  TripletGuarantees.partition_endpoint beta L w b xs nonneg sum

theorem rail_at_three : rail 3 (1/5) = 121/183 :=
  TripletGuarantees.rail_at_three

theorem rail_at_four : rail 4 (1/6) = 113/159 :=
  TripletGuarantees.rail_at_four

theorem rail_at_five : rail 5 (1/7) = 379/507 :=
  TripletGuarantees.rail_at_five

theorem rail_deficit_le (k : ℕ) (hk : 3 ≤ k) : 1 - rail k (1 / ((k : ℝ) + 2)) ≤ 2 / k :=
  TripletGuarantees.rail_deficit_le k hk

theorem peeled_deficit_ge (k : ℕ) (hk : 3 ≤ k) : 1 / (80 * (k : ℝ)) ≤ peeled k :=
  TripletGuarantees.peeled_deficit_ge k hk

theorem deficit_order_of_bounds
    (railBound : ∀ k : ℕ, 3 ≤ k → rail k (1 / ((k : ℝ) + 2)) ≤ tau k)
    (peelBound : ∀ k : ℕ, 3 ≤ k → tau k ≤ 1 - peeled k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      c/(k:ℝ) ≤ 1-tau k ∧ 1-tau k ≤ C/(k:ℝ) :=
  TripletGuarantees.deficit_order_of_bounds railBound peelBound

theorem finite_bracket_width (m : ℕ) (hm : 3 ≤ m) (f : ℝ) (hlo : 1/3 ≤ f) (hhi : f ≤ 1) :
    0 ≤ f - (((m : ℝ)-2)*f+1)/(m+1) ∧
    f - (((m : ℝ)-2)*f+1)/(m+1) ≤ 2/(m+1) :=
  TripletGuarantees.finite_bracket_width m hm f hlo hhi

theorem uniform_substitution (m : ℝ) (hm : 3 ≤ m) (f t : ℝ)
    (h : t = ((m-1)*(m-2)*f+(m-1)+t)/m^2) :
    t = ((m-2)*f+1)/(m+1) :=
  TripletGuarantees.uniform_substitution m hm f t h

theorem peeling_sum (s : ℕ) :
    (∑ i ∈ range s, (4*(s:ℤ) - 2*(i:ℤ) - 2)) = 3*(s:ℤ)^2-s :=
  TripletGuarantees.peeling_sum s

theorem score_le_card (N : Network) (T : Finset Triple) : score N T ≤ T.card :=
  TripletGuarantees.score_le_card N T

theorem tau_le_score_bound (k n : ℕ) (hn : 3 ≤ n) (T : Finset Triple)
    (hT : T ⊆ profile n) (hne : T.Nonempty) (u : ℕ)
    (h : ∀ N, Valid N n k → score N T ≤ u) : tau k ≤ (u : ℝ) / T.card :=
  TripletGuarantees.tau_le_score_bound k n hn T hT hne u h

theorem level_three_of_bounds (railBound : rail 3 (1/5) ≤ tau 3)
    (scoreBound : ∀ N, Valid N 12 3 → score N (profile 12) ≤ 497) :
    121/183 ≤ tau 3 ∧ tau 3 ≤ 497/660 :=
  TripletGuarantees.level_three_of_bounds railBound scoreBound

theorem generator_side_bound (k r s t : ℕ) (hr : r ≤ k) (hs : s ≤ r)
    (balance : t + 2*r + s = 2 + 2*t + r) :
    t + 2*r + s ≤ 5*k-1 :=
  TripletGuarantees.generator_side_bound k r s t hr hs balance

end TripletGuaranteesChallenge
