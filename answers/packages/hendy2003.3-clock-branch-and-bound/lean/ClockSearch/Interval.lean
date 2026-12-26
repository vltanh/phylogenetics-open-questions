import ClockSearch.Cube

noncomputable section
open Finset

namespace ClockSearch

lemma stationary_le_one {S : Type*} [Fintype S] (π : Stationary S) (s : S) :
    π.prob s ≤ 1 := by
  calc π.prob s ≤ ∑ v, π.prob v :=
         single_le_sum (fun v _ => π.nonneg v) (mem_univ s)
       _ = 1 := π.total

theorem upper_kernel_bounds {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (s v : S) : 0 ≤ upperKernel π a b s v ∧ upperKernel π a b s v ≤ 1 := by
  have hp := π.nonneg v
  have hp1 := stationary_le_one π v
  unfold upperKernel
  split_ifs <;> constructor <;> nlinarith

theorem upper_kernel_dominates {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) (s v : S) :
    z*(if s=v then 1 else 0)+(1-z)*π.prob v ≤ upperKernel π a b s v := by
  have hp := π.nonneg v
  have hp1 := stationary_le_one π v
  unfold upperKernel
  split_ifs <;> simp only [mul_one,mul_zero,zero_add] <;> nlinarith

theorem upper_prune_bounds {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (y : A → S) (t : Tree E A) (s : S) :
    0 ≤ upperPrune π lo hi y t s ∧ upperPrune π lo hi y t s ≤ 1 := by
  induction t generalizing s with
  | leaf e a => exact upper_kernel_bounds π (hlo e) (hhi e) s (y a)
  | fork e l r ihl ihr =>
      constructor
      · apply le_min (by norm_num)
        exact sum_nonneg fun v hv => mul_nonneg
          (upper_kernel_bounds π (hlo e) (hhi e) s v).1
          (mul_nonneg (ihl v).1 (ihr v).1)
      · exact min_le_left _ _

theorem interval_prune_upper {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi z : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (hz : Cube z) (hbox : BoxContains lo hi z)
    (y : A → S) (t : Tree E A) (s : S) :
    prune π 1 z y t s ≤ upperPrune π lo hi y t s := by
  have unit (a : Tree E A) (v : S) :
      0 ≤ prune π 1 z y a v ∧ prune π 1 z y a v ≤ 1 := by
    have h := prune_bounds π (u:=1) (by norm_num) hz y a v
    exact ⟨(pow_nonneg (by simp) _).trans h.1,h.2⟩
  induction t generalizing s with
  | leaf e a =>
      have h := upper_kernel_dominates π (hbox e).1 (hbox e).2 s (y a)
      simpa [prune,refresh,average,upperPrune,eq_comm] using h
  | fork e l r ihl ihr =>
      apply le_min (unit (.fork e l r) s).2
      rw [prune,refresh_kernel]
      apply sum_le_sum
      intro v hv
      have hprod : prune π 1 z y l v*prune π 1 z y r v ≤
          upperPrune π lo hi y l v*upperPrune π lo hi y r v :=
        mul_le_mul (ihl v) (ihr v) (unit r v).1 (upper_prune_bounds π hlo hhi y l v).1
      have hk := upper_kernel_dominates π (hbox e).1 (hbox e).2 s v
      have hcoeff : 0 ≤ z e*(if s=v then 1 else 0)+(1-z e)*π.prob v := by
        split_ifs <;> nlinarith [(hz e).1,(hz e).2,π.nonneg v]
      exact mul_le_mul hk hprod (mul_nonneg (unit l v).1 (unit r v).1)
        (upper_kernel_bounds π (hlo e) (hhi e) s v).1

theorem interval_site_upper {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi z : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (hz : Cube z) (hbox : BoxContains lo hi z)
    (y : A → S) (t : Tree E A) :
    siteProb π 1 t z y ≤ upperSite π t lo hi y := by
  exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
    (interval_prune_upper π hlo hhi hz hbox y t s) (π.nonneg s)

theorem rank_interval_contains {E M : Type*} (ranks : E → Finset M)
    {lo hi z : M → ℝ} (hlo : Cube lo) (hhi : Cube hi) (hz : Cube z)
    (hbox : BoxContains lo hi z) :
    BoxContains (rankLift ranks lo) (rankLift ranks hi) (rankLift ranks z) := by
  intro e
  constructor
  · exact prod_le_prod₀ (fun i _ => (hlo i).1) (fun i _ => (hbox i).1)
  · exact prod_le_prod₀ (fun i _ => (hz i).1) (fun i _ => (hbox i).2)

theorem interval_likelihood_upper {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {lo hi z : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hz : Cube z) (hbox : BoxContains lo hi z) :
    rankedLikelihood π t ranks data z ≤
      ∏ j, upperSite π t (rankLift ranks lo) (rankLift ranks hi) (data j) := by
  apply prod_le_prod₀
  · intro j hj
    have h := site_bounds π (u:=1) (by norm_num) (rank_lift_cube ranks hz) (data j) t
    exact (pow_nonneg (by simp) _).trans h.1
  · intro j hj
    exact interval_site_upper π (rank_lift_cube ranks hlo) (rank_lift_cube ranks hhi)
      (rank_lift_cube ranks hz) (rank_interval_contains ranks hlo hhi hz hbox) (data j) t

end ClockSearch
