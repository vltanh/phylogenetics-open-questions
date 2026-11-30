import QFour.Limits

/-! Exact Challenge signatures, proved solely from the source library. -/
namespace QFourChallenge
open QFour
open Filter
open scoped BigOperators

theorem leaves_complete (h : ℕ) : leaves (complete h)=3^h := by
  exact QFour.leaves_complete h

theorem stars_complete (h : ℕ) :
    stars (complete h)=((leaves (complete h) : ℝ)^3-(leaves (complete h) : ℝ))/24 := by
  exact QFour.stars_complete h

theorem copies_complete (h : ℕ) :
    copies (complete h)=(leaves (complete h) : ℝ)^4/312-
      (leaves (complete h) : ℝ)^2/24+(leaves (complete h) : ℝ)/26 := by
  exact QFour.copies_complete h

theorem perfect_iff_complete (T : Tree) : Perfect T ↔ ∃ h, T=complete h := by
  exact QFour.perfect_iff_complete T

theorem branch_bound (T : Tree) (N : ℝ) (hsmall : 16*(leaves T : ℝ)≤13*N) :
    contribution N T≤B N (leaves T : ℝ)-(leaves T : ℝ)*B N 1 := by
  exact QFour.branch_bound T N hsmall

theorem branch_equality (T : Tree) (N : ℝ) (hsmall : 2*(leaves T : ℝ)≤N) :
    branchDeficit N T=0 ↔ Perfect T := by
  exact QFour.branch_equality T N hsmall

theorem reachable_total {C D : Centre} (h : Reachable C D) : total C=total D := by
  exact QFour.reachable_total h

theorem reachable_value {C D : Centre} (h : Reachable C D) : value C=value D := by
  exact QFour.reachable_value h

theorem centroid (C : Centre) : ∃ D, Reachable C D ∧ balanced D := by
  exact QFour.centroid C

theorem central_quartic_stability (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    B N a+B N b+B N c+B N d+a*b*c*d+
      3*(|a+b-c-d|+|a+c-b-d|+|a+d-b-c|)^4/9984 ≤
        59*N^4/9984 := by
  exact QFour.central_quartic_stability N a b c d ha hb hc hd hs ha' hb' hc' hd'

theorem central_quartic_eq_iff (N a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=N)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N)
    (hc' : 2*c ≤ N) (hd' : 2*d ≤ N) :
    (B N a+B N b+B N c+B N d+a*b*c*d=59*N^4/9984) ↔
      a=N/4 ∧ b=N/4 ∧ c=N/4 ∧ d=N/4 := by
  exact QFour.central_quartic_eq_iff N a b c d ha hb hc hd hs ha' hb' hc' hd'

theorem tree_bound (T : Tree) : copies T≤upper (leaves T : ℝ) := by
  exact QFour.tree_bound T

theorem tree_equality (T : Tree) :
    copies T=upper (leaves T : ℝ) ↔
      ∃ C h, initial T=some C ∧ Reachable C (extremalCentre h) := by
  exact QFour.tree_equality T

theorem equality_leaf_counts (T : Tree) (he : copies T=upper (leaves T : ℝ)) :
    ∃ h, leaves T=4*3^h := by
  exact QFour.equality_leaf_counts T he

theorem extremal_leaves (h : ℕ) : leaves (extremalTree h)=4*3^h := by
  exact QFour.extremal_leaves h

theorem extremal_copies (h : ℕ) :
    copies (extremalTree h)=upper (leaves (extremalTree h) : ℝ) := by
  exact QFour.extremal_copies h

theorem extremal_size_tendsto :
    Tendsto (fun h => leaves (extremalTree h)) atTop atTop := by
  exact QFour.extremal_size_tendsto

theorem extremal_density_limit :
    Tendsto (fun h => density (extremalTree h)) atTop (nhds (59/416:ℝ)) := by
  exact QFour.extremal_density_limit

theorem ternary_inducibility : IsGreatest limitDensities (59/416:ℝ) := by
  exact QFour.ternary_inducibility

end QFourChallenge
