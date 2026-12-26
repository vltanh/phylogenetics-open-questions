module
public import CavenderQuartet.Detection
public import CavenderQuartet.Determinant
public import CavenderQuartet.Walsh
public import CavenderQuartet.Laws
public import CavenderQuartet.Score
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical

set_option maxHeartbeats 3000000
open Filter Topology Matrix

def target (z : CycleParameters) (j : Fin 8) : ℝ :=
  Fin.cases 1 (fun k => cycleMomentFormula z k) j

lemma matrix_solution (z : CycleParameters) (w : Fin 8 → ℝ)
    (h : parameterMatrix *ᵥ w = target z) :
    (∑ j, w j) = 1 ∧ cycleLaw z = mixture w := by
  have ht := congrFun h 0
  change (∑ j, (1:ℝ)*w j) = 1 at ht
  simp only [one_mul] at ht
  refine ⟨ht, unique_law _ _ ?_ (cycle_sym z) ?_ ?_⟩
  · rw [cycle_total]
    unfold mixture
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,regime,tree_total,mul_one,ht]
  · intro x
    unfold mixture regime
    apply sum_congr rfl
    intro i _
    rw [tree_sym]
  · funext i
    have hi := congrFun h i.succ
    change (∑ j, moments (regime j) i * w j) = cycleMomentFormula z i at hi
    unfold mixture
    rw [linear,cycle_moments,← hi]
    simp only [mul_comm]

lemma center : parameterMatrix *ᵥ overlapWeights = target overlap := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change (∑ j, (1:ℝ)*overlapWeights j) = 1
    norm_num [overlapWeights,Fin.sum_univ_succ]
  | succ k =>
    change (∑ j, moments (regime j) k * overlapWeights j) = cycleMomentFormula overlap k
    simp only [regime, tree_moments]
    fin_cases k <;> norm_num [highLeaves,overlapWeights,Fin.sum_univ_succ,cycleMomentFormula,overlap]

theorem overlap_witness :
    interior overlap ∧ (∀ j, 0 < overlapWeights j) ∧
      (∑ j, overlapWeights j) = 1 ∧ cycleLaw overlap = mixture overlapWeights := by
  refine ⟨?_,?_,matrix_solution overlap overlapWeights center⟩
  · intro i
    fin_cases i <;> norm_num [overlap]
  · intro j
    fin_cases j <;> norm_num [overlapWeights]

lemma positiveSolutions {I X : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X]
    (A : Matrix I I ℝ) (b : X → I → ℝ) (x : X) (v : I → ℝ)
    (hA : A.det ≠ 0) (c : Continuous b) (hv : A *ᵥ v = b x) (pos : ∀ i, 0 < v i) :
    ∀ᶠ y in 𝓝 x, ∃ w, (∀ i, 0 < w i) ∧ A *ᵥ w = b y := by
  have h := isUnit_iff_ne_zero.mpr hA
  let w (y : X) := A⁻¹ *ᵥ b y
  have he : w x = v := by
    unfold w
    rw [← hv,mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec]
  have cw : Continuous w := continuous_const.matrix_mulVec c
  have hs : ∀ᶠ y in 𝓝 x, ∀ i, 0 < w y i := by
    apply eventually_all.mpr
    intro i
    apply continuousAt_const.eventually_lt ((continuous_apply i).comp cw).continuousAt
    change 0 < w x i
    rw [he]
    exact pos i
  filter_upwards [hs] with y hy
  refine ⟨w y,hy,?_⟩
  unfold w
  rw [mulVec_mulVec,mul_nonsing_inv _ h,one_mulVec]

theorem overlap_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ overlap ∈ U ∧
      ∀ z ∈ U, interior z ∧ ∃ w : Fin 8 → ℝ,
        (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧ cycleLaw z = mixture w := by
  have c : Continuous target := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ k => exact (continuous_apply k).comp contFormula
  have hd : parameterMatrix.det ≠ 0 := matrix_determinant.trans_ne (by norm_num)
  have hs := positiveSolutions _ _ _ _ hd c center overlap_witness.2.1
  obtain ⟨U,hU,hopen,hm⟩ := mem_nhds_iff.mp ((openInterior overlap_witness.1).and hs)
  refine ⟨U,hopen,hm,fun z hz => ?_⟩
  obtain ⟨h, w,hw,eq⟩ := hU hz
  exact ⟨h,w,hw,matrix_solution _ _ eq⟩

theorem no_power_on_overlap (n : ℕ) (b : (Fin n → Pattern) → Prop) :
    sampleRisk (fun _ => cycleLaw overlap) b = sampleRisk (fun _ => mixture overlapWeights) b := by
  rw [overlap_witness.2.2.2]

end CavenderQuartet
