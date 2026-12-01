module
public import LcsNullTail.Main
public noncomputable section
namespace LcsNullTailChallenge
open LcsNullTail Filter Topology
open scoped BigOperators

theorem finite_null_cdf (q n N l : ℕ) (hq : 0 < q) (hl : 1 ≤ l) (hn : l ≤ n) (hN : n ≤ N) :
    lessCount q n N l = ((words q n).map (fun x => survival q (patterns x l) N)).sum := by
  apply LcsNullTail.finite_null_cdf <;> assumption

theorem band_exact (d : ℕ) (x y : Word) (hlen : x.length = y.length) :
    grid d x y (x.length + y.length) x.length y.length ≤ 2*d ↔
      common x y (x.length-d) := by
  apply LcsNullTail.band_exact <;> assumption

theorem rejection_persists (d : ℕ) (x y : Word) (a b : ℕ) (hlen : x.length = y.length)
    (hneg : ¬common x y (x.length-d)) :
    ¬common (x ++ [a]) (y ++ [b]) (x.length+1-d) := by
  apply LcsNullTail.rejection_persists <;> assumption

theorem orbit_counts (q n d : ℕ) (hq : 0 < q) :
    paths q d start n = tailCount q n d := by
  apply LcsNullTail.orbit_counts <;> assumption

theorem state_bound (q d : ℕ) (hq : 0 < q) :
    (reachable q d).Finite ∧ (reachable q d).ncard ≤
      (d+1) * bell (2*d) * (2*d+2)^(2*d+1) := by
  apply LcsNullTail.state_bound <;> assumption

theorem rational_series (q d : ℕ) (hq : 0 < q) :
    ∃ p r : Polynomial ℚ, r.coeff 0 = 1 ∧ ∀ n : ℕ,
      (∑ j ∈ Finset.range (n+1), r.coeff j * (tailCount q (n-j) d : ℚ)) = p.coeff n := by
  apply LcsNullTail.rational_series <;> assumption

theorem radius_two_recurrence (q n : ℕ) (hq : 0 < q) :
    (∑ j ∈ Finset.range 16, (denominator q).coeff j * (tailCount q (n+15-j) 2 : ℤ)) = 0 := by
  apply LcsNullTail.radius_two_recurrence <;> assumption

theorem mean_ball_radius_two (q : ℕ) (hq : 2 ≤ q) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (tailCount q n 2 : ℝ) / (q : ℝ)^n -
      ((q : ℝ)-1)^4 / (4*(q : ℝ)^2) * (n : ℝ)^4)
    (fun n : ℕ => (n : ℝ)^3) := by
  apply LcsNullTail.mean_ball_radius_two <;> assumption

theorem four_letter_example :
    tailCount 4 100 2 =
      195859727447538144369802042369446912501674578863790263665774628931852 := by
  apply LcsNullTail.four_letter_example <;> assumption
end LcsNullTailChallenge
