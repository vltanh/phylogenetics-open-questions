module

public import Furnas.Main

@[expose] public noncomputable section
namespace FurnasChallenge
open Furnas
open scoped BigOperators

theorem cat_eq (n : ℕ) : cat n = (catalan n : ℝ) :=
  Furnas.cat_eq n

theorem root_probability (M : Model) (n : ℕ) (i : Fin (n+1)) :
    prob M (n+2) (i.val+1) =
      (branchWeight M (n+2) (i.val+1) : ℝ) * total M (i.val+1) *
        total M (n+1-i.val) / total M (n+2) :=
  Furnas.root_probability M n i

theorem singleton (M : Model) : m M 1 1 = 1 ∧ m M 1 2 = 1 :=
  Furnas.singleton M

theorem rank_unequal_real (l r : Tree) (h : l.size < r.size) :
    ((l.fork r).rank : ℝ) = (offset (l.size + r.size) l.size : ℝ) - (W r.size : ℝ) +
      (W r.size : ℝ) * (l.rank : ℝ) + (r.rank : ℝ) :=
  Furnas.rank_unequal_real l r h

theorem fractional_unequal (l r : Tree) (h : l.size < r.size) :
    fractional (l.fork r) = (offset (l.size + r.size) l.size : ℝ) / W (l.size + r.size) +
      (W r.size : ℝ) / W (l.size + r.size) * ((l.rank : ℝ) - 1 + fractional r) :=
  Furnas.fractional_unequal l r h

theorem split_rank_moment (M : Model) (n k : ℕ) (hn : 2 ≤ n) :
    m M n k = ∑ i ∈ Finset.Icc 1 (n/2),
      split M n i * average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ)^k)) :=
  Furnas.split_rank_moment M n k hn

theorem rank_equal_real (l r : Tree) (he : l.size = r.size) (hW : l.rank ≤ W l.size) :
    let a := min l.rank r.rank
    ((l.fork r).rank : ℝ) = (offset (l.size + r.size) l.size : ℝ) +
      (↑(a-1) : ℝ) * W l.size - (a : ℝ) * (↑(a-1) : ℝ) / 2 + max (l.rank : ℝ) (r.rank : ℝ) :=
  Furnas.rank_equal_real l r he hW

theorem equal_block_moment (M : Model) (i k : ℕ)
    (h : ∀ t ∈ allTrees i, t.rank ∈ Finset.Icc 1 (W i)) :
    average M i (fun l => average M i (fun r => ((l.fork r).rank : ℝ)^k)) = block M (2*i) i k :=
  Furnas.equal_block_moment M i k h

theorem unequal_block_moment (M : Model) (n i k : ℕ)
    (hi : 0 < i) (hlt : i < n-i) (hk : k = 1 ∨ k = 2) :
    average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ)^k)) =
      block M n i k :=
  Furnas.unequal_block_moment M n i k hi hlt hk

theorem finite_moments_of_rank_support (M : Model) (n k : ℕ)
    (hn : 2 ≤ n) (hk : k = 1 ∨ k = 2)
    (support : ∀ i, 2*i = n → ∀ t ∈ allTrees i, t.rank ∈ Finset.Icc 1 (W i)) :
    m M n k = ∑ i ∈ Finset.Icc 1 (n/2), split M n i * block M n i k :=
  Furnas.finite_moments_of_rank_support M n k hn hk support

theorem yule_deficit_threshold (c v x : ℝ)
    (hc : 0 < c) (hv : 0 ≤ v) (hv1 : v < 1) (hx : 0 ≤ x) :
    4*c*v / Real.sqrt (1-v^2) ≤ x ↔ v ≤ x / Real.sqrt (x^2+16*c^2) :=
  Furnas.yule_deficit_threshold c v x hc hv hv1 hx

theorem first_cylinder_discrepancy (ρ c : ℝ) (hc : Constants ρ c) :
    U ρ 1 1 = 0 ∧ q 1 = 1/2 ∧ ρ < q 1 :=
  Furnas.first_cylinder_discrepancy ρ c hc

end FurnasChallenge
