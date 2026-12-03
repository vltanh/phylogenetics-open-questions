import LocalIndel.Defs

open scoped BigOperators

namespace LocalIndel

theorem dividedTotal_eq_sumRoutes
    (m n : ℕ) (K : Tables) (hK : Causal K) (s t d : Grid) :
    dividedTotal m n K s t d = allMass m n K s t d := by
  sorry

theorem match_marginal_mass
    (m n : ℕ) (K : Tables) (hK : Causal K) (s t d : Grid) (p : Cell m n) :
    matchMass m n K s t d p =
      atCell (forward m K s d) p *
        (convolution t K.trailing (m-p.1.val) (n-p.2.val) +
         convolution (backward m n K t d) K.internal (m-p.1.val) (n-p.2.val)) := by
  sorry

theorem endpoint_marginal_masses
    (m n : ℕ) (K : Tables) (hK : Causal K) (s t d : Grid) (p : Cell m n) :
    beginMass m n K s t d p = atCell s p *
      (convolution (backward m n K t d) K.leading (m-p.1.val) (n-p.2.val) +
       convolution t K.unmatched (m-p.1.val) (n-p.2.val)) ∧
    endMass m n K s t d p = atCell (reflect m n t) p *
      (atCell (convolution (forward m K s d) K.trailing) p +
       atCell (convolution s K.unmatched) p) := by
  sorry

theorem bracket_variational_bound
    {ι : Type*} [Fintype ι] (lower actual upper : ι → ℝ)
    (h : ∀ i, 0 ≤ lower i ∧ lower i ≤ actual i ∧ actual i ≤ upper i)
    (hpos : 0 < ∑ i, lower i) :
    variationalBound lower actual ≤ 1 - (∑ i, lower i) / (∑ i, upper i) := by
  sorry

end LocalIndel
