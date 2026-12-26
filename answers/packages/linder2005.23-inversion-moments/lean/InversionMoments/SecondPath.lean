module

public import InversionMoments.SecondEdge

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L k : ℕ} {eta : Fin L → ℝ} {X Y : Order n}

variable {f : Order n → ℂ} {g : Order n → ℝ} {c d : ℝ}

theorem expected_sq_le {x : ℝ} (h : ∀ i, 0 ≤ eta i) : expectedMoment x eta ^ 2 ≤ 1 := by
  have p : 0 ≤ intensity x eta := sum_nonneg fun i _ =>
    mul_nonneg (kernel_bounds _ _).1 (h i)
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr p))

theorem length_add (w z : Fin L → ℝ) :
    squaredLengths (w+z) = squaredLengths w + squaredLengths z := by
  simp [squaredLengths,add_mul,sum_add_distrib]

theorem nonnegative_sum (a : List (Fin L → ℝ)) (h : ∀ eta ∈ a, ∀ i, 0 ≤ eta i) :
    ∀ i, 0 ≤ a.sum i := by
  induction a with
  | nil => simp
  | cons w t ih =>
    intro i
    rw [List.sum_cons,Pi.add_apply]
    exact add_nonneg (h w (by simp) i) (ih (fun z hz => h z (by simp [hz])) i)

theorem path_bound (hn : 0 < n) (hl : 2*L ≤ n)
    (arm : List (Fin L → ℝ)) (h : ∀ eta ∈ arm, ∀ i, 0 ≤ eta i)
    (v : isOrder X) (a : Moves n L k f) (hc : 0 ≤ c) (ic : c ≤ 1)
    (u : ∀ Z, isOrder Z → 0 ≤ g Z ∧ g Z ≤ c * sqObs f Z + d) :
    0 ≤ pathAvg g arm X ∧
    pathAvg g arm X ≤ c * expectedMoment (angle n k) arm.sum ^ 2 * sqObs f X +
      (8 * squaredLengths arm.sum/n + d) := by
  induction arm generalizing X with
  | nil => simpa [pathAvg,expectedMoment,intensity,squaredLengths] using u X v
  | cons e arm ih =>
    have he : ∀ i, 0 ≤ e i := h _ (by simp)
    have hr : ∀ eta ∈ arm, ∀ i, 0 ≤ eta i := fun y hy => h y (by simp [hy])
    have p := edge_bound hn hl he v a (mul_nonneg hc (sq_nonneg _)) (fun Y w => ih hr w)
    refine ⟨p.1,p.2.trans ?_⟩
    rw [List.sum_cons,expected_add,length_add]
    have z : 0 ≤ squaredLengths e := sum_nonneg fun i _ => mul_nonneg (he i) (sq_nonneg _)
    have t := mul_le_mul_of_nonneg_right
      (show c * expectedMoment (angle n k) arm.sum ^ 2 ≤ 1 from
        (mul_le_of_le_one_right hc (expected_sq_le (nonnegative_sum _ hr))).trans ic)
      (show 0 ≤ 8 * squaredLengths e / n by positivity)
    rw [mul_add (8 : ℝ) (squaredLengths e),add_div]
    linarith only [t]

theorem pair_second (hn : 0 < n) (hl : 2*L ≤ n) (k : ℕ)
    (left right : List (Fin L → ℝ)) (X : Order n) (hX : isOrder X)
    (hLeft : ∀ eta ∈ left, ∀ j, 0 ≤ eta j)
    (hRight : ∀ eta ∈ right, ∀ j, 0 ≤ eta j) :
    squaredMean k left right X ≤ expectedMoment (angle n k) (left.sum+right.sum)^2 +
      8 * squaredLengths (left.sum+right.sum)/n := by
  have b (Y : Order n) : Moves n L k (moment k Y) :=
    ⟨fun j Z => uniform_second k _ hn ⟨by omega,by omega⟩ Y Z,
      fun e Z v => jump_bound n k _ _ e.1.isLt Y Z v⟩
  have a : Moves n L k (fun Y => moment k Y X) := by
    refine ⟨fun j Z => uniform_first k _ hn ⟨by omega,by omega⟩ Z X,?_⟩
    intro e Z v
    dsimp only
    rw [swap_moment k X (invert _ _ _),swap_moment k X Z,← star_sub,norm_star]
    exact jump_bound n k _ _ e.1.isLt X Z v
  have inner (Y : Order n) (_ : isOrder Y) :
      0 ≤ pathAvg (fun Z => ‖moment k Y Z‖^2) right X ∧
      pathAvg (fun Z => ‖moment k Y Z‖^2) right X ≤
        expectedMoment (angle n k) right.sum ^ 2 * sqObs (fun W => moment k W X) Y +
        8 * squaredLengths right.sum/n := by
    have w := path_bound hn hl right hRight hX (b Y) (by norm_num : (0:ℝ) ≤ 1)
      le_rfl (g := sqObs (moment k Y)) (d := 0)
      (fun Z _ => ⟨sq_nonneg _,by simp⟩)
    simp only [one_mul,add_zero] at w
    exact w
  have u := path_bound hn hl left hLeft hX a (sq_nonneg _)
    (expected_sq_le (nonnegative_sum _ hRight)) inner
  refine u.2.trans_eq ?_
  rw [expected_add,length_add,sqObs]
  rw [moment_self n k hn,norm_one]
  ring

theorem path_variance (n L k : ℕ) (hn : 0 < n) (hl : 2*L ≤ n)
    (left right : List (Fin L → ℝ)) (X : Order n) (hX : isOrder X)
    (hLeft : ∀ eta ∈ left, ∀ j, 0 ≤ eta j)
    (hRight : ∀ eta ∈ right, ∀ j, 0 ≤ eta j) :
    squaredMean k left right X - ‖pathMean k left right X‖^2 ≤
      8 * squaredLengths (left.sum+right.sum) / n := by
  rw [path_moment n L k hn hl left right X hLeft hRight,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sub_le_iff_le_add,add_comm]
  exact pair_second hn hl k left right X hX hLeft hRight

end InversionMoments
