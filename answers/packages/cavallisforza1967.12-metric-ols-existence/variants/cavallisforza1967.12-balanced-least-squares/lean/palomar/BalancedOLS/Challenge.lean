import Mathlib

open scoped BigOperators

namespace BalancedOLS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared loss. -/
def loss (d x : E) : ℝ := ‖d - x‖ ^ 2

/-- The positive direction is feasible on a nontrivial interval. -/
def FeasibleDir (C : Set E) (x v : E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + t • v ∈ C

/-- Finite cut-direction formulation of balanced refinement (Section 2). -/
def Balanced {ι : Type*} (C : Set E) (x : E) (v : ι → E)
    (I J : Finset ι) : Prop :=
  (∀ i ∈ I, FeasibleDir C x (v i) ∧ FeasibleDir C x (-v i)) ∧
  (∀ j ∈ J, j ∈ I ∨ ∃ S : Finset ι, j ∈ S ∧
    (∀ s ∈ S, FeasibleDir C x (v s)) ∧
    ∃ a : ι → ℝ, (∑ s ∈ S, v s) = ∑ i ∈ I, a i • v i)

def Minimizer (C : Set E) (d x : E) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, loss d x ≤ loss d y

end BalancedOLS


open scoped BigOperators
namespace BalancedOLSChallenge
open BalancedOLS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_minimizer [ProperSpace E] (C : Set E) (d : E)
    (hc : IsClosed C) (hz : (0 : E) ∈ C) :
    ∃ x, Minimizer C d x := by
  sorry

theorem refinement_ols {ι : Type*} {C : Set E} {d x : E}
    (v : ι → E) (I J : Finset ι) (w : ι → ℝ)
    (hm : Minimizer C d x) (hb : Balanced C x v I J)
    (hx : x = ∑ j ∈ J, w j • v j) :
    ∀ b : ι → ℝ, loss d x ≤ loss d (∑ j ∈ J, b j • v j) := by
  sorry

theorem exists_signed_refinement [ProperSpace E] {ι : Type*}
    (C : Set E) (d : E) (v : ι → E) (P : ι → Prop)
    (hc : IsClosed C) (hz : (0 : E) ∈ C)
    (hr : ∀ x ∈ C, ∃ (I J : Finset ι) (w : ι → ℝ),
      Balanced C x v I J ∧ x = (∑ j ∈ J, w j • v j) ∧
      (∀ j ∈ J, P j → 0 ≤ w j)) :
    ∃ (x : E) (J : Finset ι) (w : ι → ℝ), Minimizer C d x ∧
      x = (∑ j ∈ J, w j • v j) ∧ (∀ j ∈ J, P j → 0 ≤ w j) ∧
      (∀ b : ι → ℝ, loss d x ≤ loss d (∑ j ∈ J, b j • v j)) := by
  sorry

theorem pendant_normal_equations
    (a b c DB DC DBC PB PC PBC w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a*b*(DB-PB) + a*c*(DC-PC) = 0)
    (h2 : a*b*(DB-PB) + b*c*(DBC-PBC) = 0)
    (h3 : a*c*(DC-PC) + b*c*(DBC-PBC) = 0)
    (hpath : PB + PC - PBC = 2*w) :
    2*w = DB + DC - DBC := by
  sorry

theorem pendant_nonnegative
    (a b c DB DC DBC PB PC PBC w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a*b*(DB-PB) + a*c*(DC-PC) = 0)
    (h2 : a*b*(DB-PB) + b*c*(DBC-PBC) = 0)
    (h3 : a*c*(DC-PC) + b*c*(DBC-PBC) = 0)
    (hpath : PB + PC - PBC = 2*w)
    (htriangle : 0 ≤ DB + DC - DBC) :
    0 ≤ w := by
  sorry

end BalancedOLSChallenge
