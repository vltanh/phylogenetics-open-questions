import BalancedOLS.Core

open scoped BigOperators
namespace BalancedOLSChallenge
open BalancedOLS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_minimizer [ProperSpace E] (C : Set E) (d : E)
    (hc : IsClosed C) (hz : (0 : E) ∈ C) :
    ∃ x, Minimizer C d x := by
  exact BalancedOLS.exists_minimizer C d hc hz

theorem refinement_ols {ι : Type*} {C : Set E} {d x : E}
    (v : ι → E) (I J : Finset ι) (w : ι → ℝ)
    (hm : Minimizer C d x) (hb : Balanced C x v I J)
    (hx : x = ∑ j ∈ J, w j • v j) :
    ∀ b : ι → ℝ, loss d x ≤ loss d (∑ j ∈ J, b j • v j) := by
  exact BalancedOLS.refinement_ols v I J w hm hb hx

theorem exists_signed_refinement [ProperSpace E] {ι : Type*}
    (C : Set E) (d : E) (v : ι → E) (P : ι → Prop)
    (hc : IsClosed C) (hz : (0 : E) ∈ C)
    (hr : ∀ x ∈ C, ∃ (I J : Finset ι) (w : ι → ℝ),
      Balanced C x v I J ∧ x = (∑ j ∈ J, w j • v j) ∧
      (∀ j ∈ J, P j → 0 ≤ w j)) :
    ∃ (x : E) (J : Finset ι) (w : ι → ℝ), Minimizer C d x ∧
      x = (∑ j ∈ J, w j • v j) ∧ (∀ j ∈ J, P j → 0 ≤ w j) ∧
      (∀ b : ι → ℝ, loss d x ≤ loss d (∑ j ∈ J, b j • v j)) := by
  exact BalancedOLS.exists_signed_refinement C d v P hc hz hr

theorem pendant_normal_equations
    (a b c DB DC DBC PB PC PBC w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a*b*(DB-PB) + a*c*(DC-PC) = 0)
    (h2 : a*b*(DB-PB) + b*c*(DBC-PBC) = 0)
    (h3 : a*c*(DC-PC) + b*c*(DBC-PBC) = 0)
    (hpath : PB + PC - PBC = 2*w) :
    2*w = DB + DC - DBC := by
  exact BalancedOLS.pendant_normal_equations a b c DB DC DBC PB PC PBC w ha hb hc h1 h2 h3 hpath

theorem pendant_nonnegative
    (a b c DB DC DBC PB PC PBC w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a*b*(DB-PB) + a*c*(DC-PC) = 0)
    (h2 : a*b*(DB-PB) + b*c*(DBC-PBC) = 0)
    (h3 : a*c*(DC-PC) + b*c*(DBC-PBC) = 0)
    (hpath : PB + PC - PBC = 2*w)
    (htriangle : 0 ≤ DB + DC - DBC) :
    0 ≤ w := by
  exact BalancedOLS.pendant_nonnegative a b c DB DC DBC PB PC PBC w ha hb hc h1 h2 h3 hpath htriangle

end BalancedOLSChallenge
