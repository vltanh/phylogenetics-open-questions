module
public import QuartetBootstrap.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap

open scoped Classical
open Finset

namespace OLS

def profile (d : Distances) (z : ℝ) (i : Taxon) : ℝ :=
  rowTotal d i / 2 - (∑ s, opposite d s) / 6 - z / 3

def starCost (d : Distances) : ℝ :=
  ((opposite d 0 - opposite d 1)^2 + (opposite d 0 - opposite d 2)^2 +
    (opposite d 1 - opposite d 2)^2) / 6

def loss (v : Taxon → ℝ) : ℝ :=
  (∑ i, v i)^2 + 2 * (∑ i, v i ^ 2)

lemma rows (d : Distances) (i : Taxon) :
    rowTotal d i = (![d 0 + d 1 + d 2, d 0 + d 3 + d 4,
      d 1 + d 3 + d 5, d 2 + d 4 + d 5] : Taxon → ℝ) i := by
  fin_cases i <;> norm_num [rowTotal,pairDistance,first,second,Fin.sum_univ_succ] <;> ring

lemma profile_eq (d : Distances) (s : Split) :
    pendant d s = profile d (signedCentral d s) := by
  funext i
  fin_cases s <;> fin_cases i <;>
    norm_num [pendant,profile,rows,partner,pairDistance,signedCentral,opposite,first,second,
      Fin.sum_univ_succ] <;> ring

lemma decomposition (d : Distances) (s : Split) (w : Taxon → ℝ) (z : ℝ) :
    residual d s w z = starCost d - 4/3 * signedCentral d s ^ 2 +
      4/3 * (z - signedCentral d s)^2 + loss (fun i => w i - profile d z i) := by
  fin_cases s <;>
    norm_num [residual,starCost,signedCentral,opposite,loss,profile,rows,
      partner,first,second,Fin.sum_univ_succ] <;> ring

lemma loss_nonneg (v : Taxon → ℝ) : 0 ≤ loss v := by
  unfold loss
  positivity

lemma loss_zero (v : Taxon → ℝ) (h : loss v = 0) (i : Taxon) : v i = 0 := by
  have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  unfold loss at h
  apply sq_eq_zero_iff.mp
  linarith [sq_nonneg (v i),sq_nonneg (∑ j, v j)]

lemma value (d : Distances) (s : Split) :
    residual d s (pendant d s) (signedCentral d s) =
      starCost d - 4/3 * signedCentral d s ^ 2 := by
  rw [decomposition,profile_eq]
  simp [loss]

lemma contrast (d : Distances) (s t u : Split)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    residual d s (pendant d s) (signedCentral d s) =
      (opposite d t - opposite d u) ^ 2 / 4 := by
  rw [value]
  fin_cases s <;> fin_cases t <;> fin_cases u <;> try contradiction
  all_goals
    norm_num [starCost,signedCentral,Fin.sum_univ_succ]
    ring

lemma compare (d : Distances) (s t : Split) (w : Taxon → ℝ) (z : ℝ) :
    residual d t w z = residual d s (pendant d s) (signedCentral d s) +
      4/3 * (z - signedCentral d s)^2 + loss (fun i => w i - profile d z i) +
      2*z * (opposite d t - opposite d s) := by
  rw [decomposition, value]
  unfold signedCentral
  ring

lemma difference_bound (d : Distances) (s : Split) (hs : IsSmallest d s) (t : Split) :
    opposite d t - opposite d s ≤ 4 * signedCentral d s := by
  have h : opposite d t - opposite d s ≤ ∑ k, (opposite d k - opposite d s) :=
    single_le_sum (f := fun k => opposite d k - opposite d s)
      (fun k _ => sub_nonneg.mpr (hs k)) (mem_univ t)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  unfold signedCentral
  linarith

lemma minimal_central (d : Distances) (s : Split) (hs : IsSmallest d s) :
    0 ≤ signedCentral d s := by
  linarith [difference_bound d s hs s]

lemma pendant_nonneg (d : Distances) (hmetric : HasTriangleInequalities d)
    (s : Split) (i : Taxon) : 0 ≤ pendant d s i := by
  let j := partner s i
  have sym : pairDistance d j i = pairDistance d i j := by
    unfold pairDistance
    apply sum_congr rfl
    intro r _
    simp only [or_comm]
  have diag : pairDistance d j j = 0 := by
    apply sum_eq_zero
    intro r _
    have ne : first r ≠ second r := by fin_cases r <;> decide
    simp only [or_self]
    exact ite_eq_right fun h => ne (h.1.trans h.2.symm)
  have bound (k : Taxon) : pairDistance d j k ≤ pairDistance d i k + pairDistance d i j -
      (if k = j then 2 * pairDistance d i j else 0) := by
    by_cases e : k = j
    · rw [e,diag,ite_eq_left rfl]
      linarith
    · rw [ite_eq_right e,sub_zero,add_comm,← sym]
      exact hmetric j i k
  have h := sum_le_sum (s := univ) fun k _ => bound k
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left (mem_univ j)] at h
  norm_num at h
  change 0 ≤ (2 * pairDistance d i j + rowTotal d i - rowTotal d j) / 4
  unfold rowTotal
  linarith

lemma recover (d : Distances) (s t : Split) (w : Taxon → ℝ) (z : ℝ)
    (hs : 0 ≤ 2*z * (opposite d t - opposite d s))
    (he : residual d t w z ≤ residual d s (pendant d s) (signedCentral d s)) :
    w = pendant d s ∧ z = signedCentral d s ∧ 2*z * (opposite d t - opposite d s) = 0 := by
  rw [compare d s t w z] at he
  have hl := loss_nonneg (fun i => w i - profile d z i)
  have hq := sq_nonneg (z - signedCentral d s)
  have hz : z = signedCentral d s := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  refine ⟨?_,hz,by linarith⟩
  have hzero : loss (fun i => w i - profile d z i) = 0 := by linarith
  rw [profile_eq,← hz]
  exact funext fun i => sub_eq_zero.mp (loss_zero _ hzero i)

end OLS

open OLS

theorem signed_fit (d : Distances) (s t u : Split)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    (∀ (w : Taxon → ℝ) (z : ℝ),
      residual d s (pendant d s) (signedCentral d s) ≤ residual d s w z) ∧
    residual d s (pendant d s) (signedCentral d s) = (opposite d t - opposite d u) ^ 2 / 4 := by
  refine ⟨?_,contrast d s t u hst hsu htu⟩
  intro w z
  rw [value,decomposition]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (loss_nonneg _))

theorem unique_signed_fit (d : Distances) (s : Split) (w : Taxon → ℝ) (z : ℝ)
    (h : residual d s w z ≤ residual d s (pendant d s) (signedCentral d s)) :
    w = pendant d s ∧ z = signedCentral d s := by
  obtain ⟨hw,hz,_⟩ := recover d s s w z (by simp) h
  exact ⟨hw,hz⟩

theorem nonnegative_fit (d : Distances) (s : Split) (hs : IsSmallest d s)
    (hpendant : ∀ i, 0 ≤ pendant d s i) :
    NonnegativeFit (pendant d s) (signedCentral d s) ∧
    ∀ (t : Split) (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z →
      residual d s (pendant d s) (signedCentral d s) ≤ residual d t w z := by
  refine ⟨⟨minimal_central d s hs,hpendant⟩,?_⟩
  intro t w z h
  have p := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.1) (sub_nonneg.mpr (hs t))
  rw [OLS.compare d s t w z]
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (loss_nonneg _))).trans (le_add_of_nonneg_right p)

theorem unique_optimal_fit (d : Distances) (s : Split) (hs : IsSmallest d s)
    (t : Split) (w : Taxon → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (h : residual d t w z ≤ residual d s (pendant d s) (signedCentral d s)) :
    IsSmallest d t ∧ w = pendant d s ∧ z = signedCentral d s := by
  have p := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz) (sub_nonneg.mpr (hs t))
  obtain ⟨hw,he,hzero⟩ := recover d s t w z p h
  refine ⟨?_,hw,he⟩
  have hdiff := difference_bound d s hs t
  rcases mul_eq_zero.mp hzero with zero | same
  · intro u
    linarith [hs u]
  · intro u
    linarith [hs u]

theorem metric_optimal_splits (d : Distances) (hmetric : HasTriangleInequalities d)
    (s : Split) :
    IsSmallest d s ↔
      ∃ (w : Taxon → ℝ) (z : ℝ), NonnegativeFit w z ∧
        ∀ (t : Split) (w' : Taxon → ℝ) (z' : ℝ), NonnegativeFit w' z' →
          residual d s w z ≤ residual d t w' z' := by
  constructor
  · intro hs
    have h := nonnegative_fit d s hs (pendant_nonneg d hmetric s)
    exact ⟨_,_,h⟩
  · rintro ⟨w,z,hfit,best⟩
    obtain ⟨t,_,ht⟩ := exists_min_image univ (opposite d) univ_nonempty
    have small : IsSmallest d t := fun u => ht u (mem_univ u)
    have feasible := (nonnegative_fit d t small (pendant_nonneg d hmetric t)).1
    exact (unique_optimal_fit d t small s w z hfit.1 (best t _ _ feasible)).1

end QuartetBootstrap
