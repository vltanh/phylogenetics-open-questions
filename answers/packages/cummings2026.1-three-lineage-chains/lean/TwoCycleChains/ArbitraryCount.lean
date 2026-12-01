module

public import TwoCycleChains.Image

/-! Every finite positive cycle count has a nonempty open compression region.
The index k means k+1 cycles with k ordinary connecting edges. -/

@[expose] public section

-- BEGIN ARBITRARY DEFINITIONS
namespace TwoCycleChains
noncomputable section
open scoped BigOperators

abbrev ManyInput (k : ℕ) := (Fin (k+1) → Fin 3 → ℝ) × (Fin k → ℝ)

def positiveMany {k : ℕ} (p : ManyInput k) : Prop :=
  (∀ i j, 0 < p.1 i j ∧ p.1 i j < 1) ∧
  (∀ i, 0 < p.2 i ∧ p.2 i < 1)

def manyA {k : ℕ} (p : ManyInput k) : ℝ :=
  (∏ i, survive2 (p.1 i 0) (p.1 i 1) (p.1 i 2)) * ∏ i, p.2 i

def manyB {k : ℕ} (p : ManyInput k) : ℝ :=
  (∏ i, survive3 (p.1 i 0) (p.1 i 1) (p.1 i 2)) * (∏ i, p.2 i)^3

/-- Commutation permits listing the cycle factors before their spacers. -/
def manyPairs {k : ℕ} (p : ManyInput k) : List (ℝ × ℝ) :=
  List.ofFn (fun i => (survive2 (p.1 i 0) (p.1 i 1) (p.1 i 2),
    survive3 (p.1 i 0) (p.1 i 1) (p.1 i 2))) ++
  List.ofFn (fun i => (p.2 i, (p.2 i)^3))

def manyKernel {k : ℕ} (p : ManyInput k) : Kernel 7 := chain3 (manyPairs p)

def manyRegion (k : ℕ) : Set (ManyInput k) :=
  {p | positiveMany p ∧ HalfInterior (manyA p) (manyB p)}

/-- At epsilon=0 the first cycle is an asymmetric positive tree mimic;
the other cycles and all spacers are identity transitions. Positive epsilon
moves every padded factor into the positive finite parameter domain. -/
def paddedMany (k : ℕ) (epsilon : ℝ) : ManyInput k :=
  (Fin.cases ![1/2, 131/155, 119/155]
    (fun _ => ![1/2, 1-epsilon, 1-epsilon]), fun _ => 1-epsilon)

end
end TwoCycleChains
-- END ARBITRARY DEFINITIONS

namespace TwoCycleChains
open scoped BigOperators

theorem many_kernel_coordinates {k : ℕ} (p : ManyInput k) :
    manyKernel p = kernel3 (manyA p) (manyB p) := by
  simp [manyKernel, chain_formula, manyPairs, totalA, totalB,
    List.map_ofFn, Fin.prod_ofFn, Finset.prod_pow, manyA, manyB, Fin.prod_univ_succ, mul_assoc]

theorem many_A_continuous (k : ℕ) : Continuous (manyA : ManyInput k → ℝ) := by
  unfold manyA survive2
  fun_prop

theorem many_B_continuous (k : ℕ) : Continuous (manyB : ManyInput k → ℝ) := by
  unfold manyB survive3
  fun_prop

theorem many_interior_open (k : ℕ) :
    IsOpen {p : ManyInput k | HalfInterior (manyA p) (manyB p)} := by
  have hS : Continuous (fun p : ManyInput k => halfS (manyA p)) := by
    unfold halfS
    exact (continuous_const.mul (many_A_continuous k)).sub continuous_const
  have hD : Continuous (fun p : ManyInput k => halfD (manyA p) (manyB p)) := by
    unfold halfD
    exact ((continuous_const.mul (many_B_continuous k)).sub (hS.pow 3)).sub
      (continuous_const.mul hS)
  exact (isOpen_lt continuous_const hS).inter
    ((isOpen_lt hS continuous_const).inter
      ((isOpen_lt continuous_const hD).inter
        ((isOpen_lt hD (continuous_const.mul (hS.pow 3))).inter
          (isOpen_lt hD ((continuous_const.mul hS).mul
            ((continuous_const.sub hS).pow 2))))))

/-- Theorem 13: the region is open in all 4k+3 unrestricted real parameters. -/
theorem many_region_open (k : ℕ) : IsOpen (manyRegion k) := by
  have hc : IsOpen {p : ManyInput k | ∀ i j, 0 < p.1 i j ∧ p.1 i j < 1} := by
    simp only [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    have he : Continuous (fun p : ManyInput k => p.1 i j) := by fun_prop
    exact (isOpen_lt continuous_const he).inter (isOpen_lt he continuous_const)
  have he : IsOpen {p : ManyInput k | ∀ i, 0 < p.2 i ∧ p.2 i < 1} := by
    simp only [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    have he : Continuous (fun p : ManyInput k => p.2 i) := by fun_prop
    exact (isOpen_lt continuous_const he).inter (isOpen_lt he continuous_const)
  exact (hc.inter he).inter (many_interior_open k)

theorem padded_many_continuous (k : ℕ) : Continuous (paddedMany k) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) i
    · fin_cases j <;> dsimp [paddedMany] <;> fun_prop
    · fin_cases j <;> dsimp [paddedMany] <;> fun_prop
  · apply continuous_pi
    intro i
    change Continuous (fun ε : ℝ => 1 - ε)
    fun_prop

theorem padded_many_positive (k : ℕ) {epsilon : ℝ}
    (h0 : 0 < epsilon) (h1 : epsilon < 1) : positiveMany (paddedMany k epsilon) := by
  constructor
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · fin_cases j <;> norm_num [paddedMany]
    · fin_cases j
      · norm_num [paddedMany]
      · change 0 < 1-epsilon ∧ 1-epsilon < 1
        constructor <;> linarith
      · change 0 < 1-epsilon ∧ 1-epsilon < 1
        constructor <;> linarith
  · intro i
    change 0 < 1-epsilon ∧ 1-epsilon < 1
    constructor <;> linarith

theorem padded_many_zero (k : ℕ) :
    manyA (paddedMany k 0) = 28/31 ∧
    manyB (paddedMany k 0) = (28/31)^3 := by
  constructor <;>
    norm_num [manyA, manyB, paddedMany, Fin.prod_univ_succ, survive2, survive3]

theorem padded_zero_interior (k : ℕ) :
    HalfInterior (manyA (paddedMany k 0)) (manyB (paddedMany k 0)) := by
  rw [(padded_many_zero k).1, (padded_many_zero k).2]
  norm_num [HalfInterior, halfS, halfD]

/-- A small strictly positive epsilon suffices for every fixed finite k.
There is no assertion of one common epsilon working for unbounded k. -/
theorem many_region_nonempty (k : ℕ) : (manyRegion k).Nonempty := by
  let U : Set ℝ := {epsilon | HalfInterior
    (manyA (paddedMany k epsilon)) (manyB (paddedMany k epsilon))}
  have hU : IsOpen U := (many_interior_open k).preimage (padded_many_continuous k)
  have hz : (0 : ℝ) ∈ U := padded_zero_interior k
  obtain ⟨delta, hd, hball⟩ := Metric.isOpen_iff.mp hU 0 hz
  let epsilon : ℝ := min delta 1 / 2
  have hmin : 0 < min delta (1 : ℝ) := lt_min hd zero_lt_one
  have he : 0 < epsilon := by dsimp [epsilon]; positivity
  have hed : epsilon < delta := by
    have hle : min delta (1 : ℝ) ≤ delta := min_le_left _ _
    dsimp [epsilon]
    linarith
  have he1 : epsilon < 1 := by
    have hle : min delta (1 : ℝ) ≤ 1 := min_le_right _ _
    dsimp [epsilon]
    linarith
  have heU : epsilon ∈ U := hball (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos he] using hed)
  exact ⟨paddedMany k epsilon, padded_many_positive k he he1, heU⟩

theorem arbitrary_count_equivalence {k : ℕ} (p : ManyInput k)
    (h : p ∈ manyRegion k) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      manyKernel p = cycle3 (1/2) x y := by
  obtain ⟨hpos, hs, hs2, hd, hd1, hd2⟩ := h
  have hf : HalfFeasible (manyA p) (manyB p) := ⟨hs, hs2, hd.le, hd1, hd2⟩
  obtain ⟨hx, hx1, hy, hy1, ha, hb⟩ := half_image_inverse hf
  refine ⟨halfX (manyA p) (manyB p), halfY (manyA p) (manyB p), hx, hx1, hy, hy1, ?_⟩
  rw [many_kernel_coordinates, cycle_reduction, ha, hb]

end TwoCycleChains
