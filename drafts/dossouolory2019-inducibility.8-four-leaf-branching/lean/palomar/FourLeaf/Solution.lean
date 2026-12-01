import FourLeaf.Main

/-! Exact Challenge signatures, proved solely from the source library. -/
namespace FourLeafChallenge
open FourLeaf
open Filter
open scoped BigOperators

theorem rootAlloc_eq_cross {n : ℕ} (a : Fin n → ℕ) :
    rootAlloc a = cross (fun i => (a i : ℝ)) := by
  exact FourLeaf.rootAlloc_eq_cross a

theorem cubic_nonnegative {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ moment x 1^3-3*moment x 1*moment x 2+2*moment x 3 := by
  exact FourLeaf.cubic_nonnegative x hx

theorem universal_quartic {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ form (18/31) x := by
  exact FourLeaf.universal_quartic x hx

theorem four_quartic {n : ℕ} (hn : n≤4) (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ form (4/7) x := by
  exact FourLeaf.four_quartic hn x hx

theorem universal_zero_support {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i)
    (hs : 0<∑i,x i) (hz : form (18/31) x=0) :
    ((Finset.univ.filter (fun i => x i≠0)).card=1 ∨
      (Finset.univ.filter (fun i => x i≠0)).card=5) ∧
    (∀i j,0< x i → 0< x j → x i=x j) := by
  exact FourLeaf.universal_zero_support x hx hs hz

theorem four_zero_support {n : ℕ} (hn : n≤4) (x : Fin n → ℝ) (hx : ∀i,0≤ x i)
    (hs : 0<∑i,x i) (hz : form (4/7) x=0) :
    ((Finset.univ.filter (fun i => x i≠0)).card=1 ∨
      (Finset.univ.filter (fun i => x i≠0)).card=4) ∧
    (∀i j,0< x i → 0< x j → x i=x j) := by
  exact FourLeaf.four_zero_support hn x hx hs hz

theorem deficit_node (c : ℝ) (n : ℕ) (child : Fin n → Tree) :
    deficit c (.node n child) = (∑i,deficit c (child i)) +
      form c (fun i => (leaves (child i) : ℝ)) +
      6*(moment (fun i => (leaves (child i) : ℝ)) 1^3-
        3*moment (fun i => (leaves (child i) : ℝ)) 1*
          moment (fun i => (leaves (child i) : ℝ)) 2+
        2*moment (fun i => (leaves (child i) : ℝ)) 3) := by
  exact FourLeaf.deficit_node c n child

theorem finite_universal_bound (d : ℕ) (T : Tree) (hT : Valid d T) :
    24*copies T ≤ (18/31:ℝ)*((leaves T : ℝ)^4-(leaves T : ℝ)) := by
  exact FourLeaf.finite_universal_bound d T hT

theorem finite_four_bound (T : Tree) (hT : Valid 4 T) :
    24*copies T ≤ (4/7:ℝ)*((leaves T : ℝ)^4-(leaves T : ℝ)) := by
  exact FourLeaf.finite_four_bound T hT

theorem complete_four_count (h : ℕ) :
    copies (complete 4 h) =
      (5*((4:ℝ)^h)^4-21*((4:ℝ)^h)^3+16*(4:ℝ)^h)/210 := by
  exact FourLeaf.complete_four_count h

theorem complete_five_count (h : ℕ) :
    copies (complete 5 h) =
      (6*((5:ℝ)^h)^4-31*((5:ℝ)^h)^3+25*(5:ℝ)^h)/248 := by
  exact FourLeaf.complete_five_count h

theorem complete_four_limit : Tendsto (fun h => density (complete 4 h)) atTop (nhds (4/7:ℝ)) := by
  exact FourLeaf.complete_four_limit

theorem complete_five_limit : Tendsto (fun h => density (complete 5 h)) atTop (nhds (18/31:ℝ)) := by
  exact FourLeaf.complete_five_limit

theorem inducibility_four : IsGreatest (limitDensities 4) (4/7:ℝ) := by
  exact FourLeaf.inducibility_four

theorem inducibility_ge_five (d : ℕ) (hd : 5≤ d) :
    IsGreatest (limitDensities d) (18/31:ℝ) := by
  exact FourLeaf.inducibility_ge_five d hd

theorem unbounded_inducibility : IsGreatest allLimitDensities (18/31:ℝ) := by
  exact FourLeaf.unbounded_inducibility

end FourLeafChallenge
