module

public import SDPBeam.Defs

public section

open scoped BigOperators

namespace SDPBeam

theorem cherry_contraction_cost {ι : Type*} [Fintype ι]
    (other cherry : ℝ) (left right weight : ι → ℝ) :
    originalCherryCost other cherry left right weight =
      quotientCherryCost other cherry left right weight := by
  unfold originalCherryCost quotientCherryCost
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sorted_row_floor {n : ℕ} (d w : Fin (n + 3) → ℝ)
    (hsorted : Monotone d) (hnonneg : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hfirst : w 0 ≤ 1 / 2)
    (hsecond : w 0 + w 1 ≤ 3 / 4) :
    rowFloor d ≤ ∑ i, w i * d i := by
  have htail : (∑ i : Fin (n + 1), w i.succ.succ) = 1 - w 0 - w 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    change w 0 + (w 1 + ∑ i : Fin (n + 1), w i.succ.succ) = 1 at hsum
    linarith
  have htailScore : (∑ i : Fin (n + 1), w i.succ.succ) * d 2 ≤
      ∑ i : Fin (n + 1), w i.succ.succ * d i.succ.succ := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hsorted (by
      change 2 ≤ i.val + 1 + 1
      omega)) (hnonneg _)
  have hzero : d 0 ≤ d 1 := hsorted (by change (0 : ℕ) ≤ 1; omega)
  have hone : d 1 ≤ d 2 := hsorted (by change (1 : ℕ) ≤ 2; omega)
  have hfirstGap := mul_nonneg (sub_nonneg.mpr hfirst) (sub_nonneg.mpr hzero)
  have hsecondGap := mul_nonneg (sub_nonneg.mpr hsecond) (sub_nonneg.mpr hone)
  rw [htail] at htailScore
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  change rowFloor d ≤ w 0 * d 0 + (w 1 * d 1 +
    ∑ i : Fin (n + 1), w i.succ.succ * d i.succ.succ)
  unfold rowFloor
  nlinarith only [htailScore, hfirstGap, hsecondGap]

theorem disjoint_cherries_strengthen_floor {ι : Type*} [Fintype ι]
    (base actual penalty : ι → ℝ) (endpoints : Fin 4 → ι)
    (hdistinct : Function.Injective endpoints)
    (hbase : ∀ i, base i ≤ actual i)
    (hcherry : ∀ e, base (endpoints e) + penalty (endpoints e) ≤ actual (endpoints e)) :
    ((∑ i, base i) + ∑ e, penalty (endpoints e)) / 2 ≤ (∑ i, actual i) / 2 := by
  classical
  have hsum :
      (∑ e, penalty (endpoints e)) ≤
        ∑ e, (actual (endpoints e) - base (endpoints e)) :=
    Finset.sum_le_sum fun e _ => by linarith [hcherry e]
  have himage :
      (∑ e, (actual (endpoints e) - base (endpoints e))) =
        ∑ i ∈ Finset.univ.image endpoints, (actual i - base i) := by
    symm
    apply Finset.sum_image
    intro a _ b _ hab
    exact hdistinct hab
  have htotal : (∑ i ∈ Finset.univ.image endpoints, (actual i - base i)) ≤
      ∑ i, (actual i - base i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      sub_nonneg.mpr (hbase i)
  rw [himage] at hsum
  have hdelta := hsum.trans htotal
  rw [Finset.sum_sub_distrib] at hdelta
  linarith

theorem certified_frontier_interval {T : Type*} (score : T → ℝ) (incumbent : T)
    (rootFloor discarded live : ℝ)
    (hroot : ∀ tree, rootFloor ≤ score tree)
    (hcover : ∀ tree, score incumbent ≤ score tree ∨
      discarded ≤ score tree ∨ live ≤ score tree) :
    (∀ tree, certifiedLower rootFloor (score incumbent) discarded live ≤ score tree) ∧
      (∃ tree, score tree = score incumbent) := by
  refine ⟨?_, incumbent, rfl⟩
  intro tree
  refine max_le (hroot tree) ?_
  rcases hcover tree with h | h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans h)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans h)

end SDPBeam
