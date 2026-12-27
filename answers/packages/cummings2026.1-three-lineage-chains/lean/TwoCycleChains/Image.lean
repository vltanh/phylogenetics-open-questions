module

public import TwoCycleChains.Main

/-! Exact half-inheritance stochastic image and an open ambiguity in cycle count. -/

@[expose] public section
namespace TwoCycleChains
open scoped BigOperators

/-- Theorem 10, forward direction. Positivity of both parental lengths is retained. -/
theorem half_image_forward {x y : ℝ} (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hy1 : y<1) :
    HalfFeasible (survive2 (1/2) x y) (survive3 (1/2) x y) := by
  have hs : halfS (survive2 (1/2) x y) = x+y := by
    unfold halfS survive2
    ring
  have hd : halfD (survive2 (1/2) x y) (survive3 (1/2) x y) =
      3*(x+y)*(x-y)^2 := by
    unfold halfD halfS survive2 survive3
    ring
  unfold HalfFeasible
  rw [hs, hd]
  have hp : 0 < x+y := by linarith
  have hx' : 0 < 1-x := by linarith
  have hy' : 0 < 1-y := by linarith
  refine ⟨hp, by linarith, by positivity, ?_, ?_⟩
  · have hgap : 0 < 12*(x+y)*x*y := by positivity
    nlinarith
  · have hgap : 0 < 12*(x+y)*(1-x)*(1-y) := by positivity
    nlinarith

/-- Theorem 10, constructive inverse. -/
theorem half_image_inverse {a b : ℝ} (h : HalfFeasible a b) :
    0 < halfX a b ∧ halfX a b < 1 ∧ 0 < halfY a b ∧ halfY a b < 1 ∧
    survive2 (1/2) (halfX a b) (halfY a b) = a ∧
    survive3 (1/2) (halfX a b) (halfY a b) = b := by
  let s := halfS a
  let d := halfD a b
  let r := Real.sqrt (d/(3*s))
  change 0<s ∧ s<2 ∧ 0≤d ∧ d<3*s^3 ∧ d<3*s*(2-s)^2 at h
  obtain ⟨hs, hs2, hd, hd1, hd2⟩ := h
  have hden : 0 < 3*s := by positivity
  have hq : 0 ≤ d/(3*s) := div_nonneg hd hden.le
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = d/(3*s) := Real.sq_sqrt hq
  have hmul : 3*s*r^2 = d := by
    rw [hr2]
    field_simp [ne_of_gt hs]
  have hq1 : d/(3*s) < s^2 := (div_lt_iff₀ hden).2 (by nlinarith)
  have hq2 : d/(3*s) < (2-s)^2 := (div_lt_iff₀ hden).2 (by nlinarith)
  have hrs : r < s := by
    by_contra hn
    have hle : s ≤ r := le_of_not_gt hn
    have hm : 0 ≤ (r-s)*(r+s) := mul_nonneg (sub_nonneg.mpr hle) (by linarith)
    nlinarith
  have hrt : r < 2-s := by
    by_contra hn
    have hle : 2-s ≤ r := le_of_not_gt hn
    have hm : 0 ≤ (r-(2-s))*(r+(2-s)) :=
      mul_nonneg (sub_nonneg.mpr hle) (by linarith)
    nlinarith
  have hsdef : s=4*a-2 := rfl
  have hddef : d=32*b-s^3-12*s := rfl
  change 0<(s+r)/2 ∧ (s+r)/2<1 ∧ 0<(s-r)/2 ∧ (s-r)/2<1 ∧
    survive2 (1/2) ((s+r)/2) ((s-r)/2)=a ∧
    survive3 (1/2) ((s+r)/2) ((s-r)/2)=b
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · unfold survive2
    nlinarith
  · unfold survive3
    nlinarith [hmul, hddef]

theorem half_image_iff (a b : ℝ) :
    HalfFeasible a b ↔ ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      survive2 (1/2) x y=a ∧ survive3 (1/2) x y=b := by
  constructor
  · intro h
    exact ⟨halfX a b, halfY a b, half_image_inverse h⟩
  · rintro ⟨x, y, hx, hx1, hy, hy1, rfl, rfl⟩
    exact half_image_forward hx hx1 hy hy1


/-- The inverse is unique up to exchanging the parental edges. -/
theorem half_image_unique {x y u v : ℝ} (hxy : x+y ≠ 0)
    (ha : survive2 (1/2) x y = survive2 (1/2) u v)
    (hb : survive3 (1/2) x y = survive3 (1/2) u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have hs : x+y=u+v := by
    dsimp [survive2] at ha
    nlinarith
  have hdx : halfD (survive2 (1/2) x y) (survive3 (1/2) x y) =
      3*(x+y)*(x-y)^2 := by
    unfold halfD halfS survive2 survive3
    ring
  have hdu : halfD (survive2 (1/2) u v) (survive3 (1/2) u v) =
      3*(u+v)*(u-v)^2 := by
    unfold halfD halfS survive2 survive3
    ring
  rw [ha, hb] at hdx
  rw [← hs] at hdu
  have hm : (3*(x+y))*((x-y)^2-(u-v)^2)=0 := by nlinarith
  have hn : 3*(x+y) ≠ 0 := mul_ne_zero (by norm_num) hxy
  have hd : (x-y)^2-(u-v)^2=0 := (mul_eq_zero.mp hm).resolve_left hn
  have hf : ((x-y)-(u-v))*((x-y)+(u-v))=0 := by nlinarith
  rcases mul_eq_zero.mp hf with hminus | hplus
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- Corollary 11. A closed-form single-cycle compression certificate. -/
theorem single_cycle_compression (ps : List (ℝ × ℝ))
    (h : HalfFeasible (totalA ps) (totalB ps)) :
    chain3 ps = cycle3 (1/2) (halfX (totalA ps) (totalB ps))
      (halfY (totalA ps) (totalB ps)) := by
  obtain ⟨hx, hx1, hy, hy1, ha, hb⟩ := half_image_inverse h
  rw [chain_formula, cycle_reduction, ha, hb]

theorem two_kernel_coordinates (p : TwoCycleInput) :
    twoKernel p = kernel3 (twoA p) (twoB p) := by
  simp only [twoKernel, edge3, cycle_reduction, kernel_multiplication, twoA, twoB]

/-- Theorem 12. The overlap contains a nonempty open set in all seven unrestricted
positive parameters of the two-cycle chain, including the spacer edge. -/
theorem collision_region_open : IsOpen collisionRegion := by
  have hp : IsOpen {p : TwoCycleInput | positiveInput p} := by
    change IsOpen {p : TwoCycleInput | ∀ i, 0 < p i ∧ p i < 1}
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hS : Continuous (fun p : TwoCycleInput => halfS (twoA p)) := by
    unfold halfS twoA survive2
    fun_prop
  have hD : Continuous (fun p : TwoCycleInput => halfD (twoA p) (twoB p)) := by
    unfold halfD halfS twoA twoB survive2 survive3
    fun_prop
  have hI : IsOpen {p : TwoCycleInput | HalfInterior (twoA p) (twoB p)} := by
    exact (isOpen_lt continuous_const hS).inter
      ((isOpen_lt hS continuous_const).inter
        ((isOpen_lt continuous_const hD).inter
          ((isOpen_lt hD (continuous_const.mul (hS.pow 3))).inter
            (isOpen_lt hD ((continuous_const.mul hS).mul
              ((continuous_const.sub hS).pow 2))))))
  exact hp.inter hI

theorem count_witness_coordinates :
    twoA countWitness = 8019/10000 ∧
    twoB countWitness = 130688602011/250000000000 := by
  norm_num [twoA, twoB, countWitness, survive2, survive3]

theorem count_witness_interior : countWitness ∈ collisionRegion := by
  constructor
  · intro i
    fin_cases i <;> norm_num [countWitness]
  · rw [count_witness_coordinates.1, count_witness_coordinates.2]
    norm_num [HalfInterior, halfS, halfD]

theorem open_count_equivalence (p : TwoCycleInput) (h : p ∈ collisionRegion) :
    ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      twoKernel p = cycle3 (1/2) x y := by
  obtain ⟨hpos, hs, hs2, hd, hd1, hd2⟩ := h
  have hf : HalfFeasible (twoA p) (twoB p) := ⟨hs, hs2, hd.le, hd1, hd2⟩
  obtain ⟨hx, hx1, hy, hy1, ha, hb⟩ := half_image_inverse hf
  refine ⟨halfX (twoA p) (twoB p), halfY (twoA p) (twoB p), hx, hx1, hy, hy1, ?_⟩
  rw [two_kernel_coordinates, cycle_reduction, ha, hb]

end TwoCycleChains
