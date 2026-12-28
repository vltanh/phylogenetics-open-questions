import PositiveOLS.Defs

open scoped BigOperators
namespace PositiveOLS

theorem nearest_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (C : Set E) (hc : IsClosed C) (hne : C.Nonempty) (d : E) :
    ∃ x : E, Nearest C d x := by
  obtain ⟨x₀,h₀⟩ := hne
  let K := C ∩ Metric.closedBall d (dist x₀ d)
  have hKc : IsClosed K := hc.inter Metric.isClosed_closedBall
  have hK : IsCompact K :=
    (isCompact_closedBall d (dist x₀ d)).of_isClosed_subset hKc Set.inter_subset_right
  have hKn : K.Nonempty := ⟨x₀,h₀,Metric.mem_closedBall.mpr le_rfl⟩
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hKn
    (continuous_const.dist continuous_id).continuousOn
  refine ⟨x,hx.1,?_⟩
  intro y hy
  -- Use x₀ itself, which is in K.
  have hx₀K : x₀ ∈ K := ⟨h₀,Metric.mem_closedBall.mpr le_rfl⟩
  have hxd' : dist d x ≤ dist d x₀ := hmin hx₀K
  have hdy : dist d x ≤ dist d y := by
    by_cases hyK : y ∈ K
    · exact hmin hyK
    · have hnot : ¬ dist y d ≤ dist x₀ d := by
        intro h
        exact hyK ⟨hy,Metric.mem_closedBall.mpr h⟩
      rw [dist_comm d x₀] at hxd'
      rw [dist_comm d y]
      exact hxd'.trans (le_of_lt (lt_of_not_ge hnot))
  simpa [dist_eq_norm] using hdy

theorem ray_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {d x v : E} (hm : Nearest C d x) (hv : LocalRay C x v) :
    inner ℝ (d-x) v ≤ 0 := by
  by_contra! h
  obtain ⟨ε,hε,hdir⟩ := hv
  let q : ℝ := ‖v‖^2
  have hq : 0 ≤ q := sq_nonneg _
  have hq1 : 0 < q+1 := by linarith
  let t := min ε (inner ℝ (d-x) v / (q+1))
  have ht : 0 < t := lt_min hε (div_pos h hq1)
  have htε : t ≤ ε := min_le_left _ _
  have htr : t ≤ inner ℝ (d-x) v / (q+1) := min_le_right _ _
  have htq1 := (le_div_iff₀ hq1).mp htr
  have htq : t*q ≤ inner ℝ (d-x) v := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left htq ht.le
  have hpos := mul_pos ht h
  have hmin := hm.2 _ (hdir t ht.le htε)
  have hs : ‖d-x‖^2 ≤ ‖d-(x+t • v)‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmin 2
  rw [show d-(x+t • v) = (d-x)-t • v by abel,
      norm_sub_sq_real (d-x) (t • v),real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht.le] at hs
  dsimp [q] at hmul
  nlinarith [hmul,hpos]

theorem balanced_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {d x v : E} (hm : Nearest C d x) (hv : Balanced C x v) :
    inner ℝ (d-x) v = 0 := by
  classical
  obtain ⟨m,w,hw,hr,hs⟩ := hv
  have hn (i : Fin (m+1)) : inner ℝ (d-x) (w i) ≤ 0 := ray_nonpos hm (hr i)
  have hsum : (∑ i, inner ℝ (d-x) (w i)) = 0 := by
    rw [← inner_sum,hs,inner_zero_right]
  have hle : -inner ℝ (d-x) (w 0) ≤ ∑ i, -inner ℝ (d-x) (w i) :=
    Finset.single_le_sum (fun i _ => neg_nonneg.mpr (hn i)) (Finset.mem_univ 0)
  rw [Finset.sum_neg_distrib,hsum,neg_zero] at hle
  rw [hw] at hle
  have h0 := hn 0
  rw [hw] at h0
  linarith

theorem balanced_refinement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {d x : E} (V : Set E)
    (hm : Nearest C d x) (hb : ∀ v ∈ V, Balanced C x v) :
    ∀ u ∈ Submodule.span ℝ V, ‖d-x‖ ≤ ‖d-(x+u)‖ := by
  let K : Submodule ℝ E :=
    { carrier := {v | inner ℝ (d-x) v = 0}
      zero_mem' := inner_zero_right _
      add_mem' := by
        intro a b ha hb
        change inner ℝ (d-x) a = 0 at ha
        change inner ℝ (d-x) b = 0 at hb
        change inner ℝ (d-x) (a+b) = 0
        rw [inner_add_right,ha,hb,add_zero]
      smul_mem' := by
        intro a b hb
        change inner ℝ (d-x) b = 0 at hb
        change inner ℝ (d-x) (a • b) = 0
        rw [real_inner_smul_right,hb,mul_zero] }
  have hVK : Submodule.span ℝ V ≤ K :=
    Submodule.span_le.mpr (fun v hv => balanced_zero hm (hb v hv))
  intro u hu
  have hz : inner ℝ (d-x) u = 0 := hVK hu
  have heq : ‖d-(x+u)‖^2 = ‖d-x‖^2 + ‖u‖^2 := by
    rw [show d-(x+u) = (d-x)-u by abel,norm_sub_sq_real,hz]
    ring
  nlinarith [sq_nonneg ‖u‖,norm_nonneg (d-x),norm_nonneg (d-(x+u))]

theorem pendant_nonnegative (a b c p : ℝ) (ht : c ≤ a+b) (hp : 2*p = a+b-c) : 0 ≤ p := by linarith

theorem pendant_positive (a b c p : ℝ) (ht : c < a+b) (hp : 2*p = a+b-c) : 0 < p := by linarith

end PositiveOLS
