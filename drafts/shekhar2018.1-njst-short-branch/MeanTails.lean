module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst
open Finset MeasureTheory ProbabilityTheory Real
open scoped ProbabilityTheory NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def empirical {m : ℕ} (Y : Fin m → Ω → ℝ) (ω : Ω) := (∑j,Y j ω)/(m:ℝ)

theorem bounded_mean {m : ℕ} (hm : 0<m) (Y : Fin m→Ω→ℝ) {a b d τ : ℝ} (hab : a<b) (ht : 0≤τ)
    (ind : iIndepFun Y μ) (meas : ∀j, Measurable (Y j))
    (range : ∀j, ∀ᵐ ω ∂μ, Y j ω∈Set.Icc a b) (mean : ∀j, ∫ ω, Y j ω ∂μ=d) :
    μ.real {ω | τ ≤ |empirical Y ω-d|} ≤ 2*exp (-2*m*τ^2/(b-a)^2) := by
  let Z (j : Fin m) (ω : Ω) := Y j ω-d
  let C : ℝ≥0 := (‖b-a‖₊/2)^2
  have cen (j : Fin m) : HasSubgaussianMGF (Z j) C μ := by
    simpa [Z,C,mean j] using hasSubgaussianMGF_of_mem_Icc (meas j).aemeasurable (range j)
  have iz : iIndepFun Z μ := ind.comp (fun _ z => z-d) (fun _ => measurable_id.sub_const d)
  have minus : iIndepFun (fun j => -(Z j)) μ := iz.comp (fun _ z => -z) (fun _ => measurable_neg)
  have pm : 0<(m:ℝ) := by exact_mod_cast hm
  have pe : 0≤(m:ℝ)*τ := mul_nonneg pm.le ht
  have ub := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun iz (s:=Finset.univ)
    (c:=fun _ => C) (fun i _ => cen i) pe
  have lb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun minus (s:=Finset.univ)
    (c:=fun _ => C) (fun i _ => (cen i).neg) pe
  let U := {ω | (m:ℝ)*τ≤∑j,Z j ω}
  let L := {ω | (m:ℝ)*τ≤∑j,(-Z j) ω}
  have event : {ω | τ ≤ |empirical Y ω-d|} ⊆ U∪L := by
    intro ω h
    have mul : (m:ℝ)*empirical Y ω=∑j,Y j ω := by unfold empirical; field_simp
    have s : (∑j,Z j ω)=(m:ℝ)*(empirical Y ω-d) := by simp [Z,Finset.sum_sub_distrib,mul_sub,mul]
    change τ≤|empirical Y ω-d| at h
    rcases le_abs.mp h with h|h
    · left; change _≤∑j,Z j ω; rw [s]; exact mul_le_mul_of_nonneg_left h pm.le
    · right; change _≤∑j, -(Z j ω); rw [Finset.sum_neg_distrib,s]; nlinarith [mul_nonneg pm.le (sub_nonneg.mpr h)]
  have exponent : -((m:ℝ)*τ)^2/(2*((∑_j : Fin m,C : ℝ≥0):ℝ))= -2*m*τ^2/(b-a)^2 := by
    simp [C,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)]
    field_simp
  rw [exponent] at ub lb
  calc
    _ ≤ μ.real (U∪L) := measureReal_mono event
    _ ≤ μ.real U+μ.real L := measureReal_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add ub lb

omit [IsProbabilityMeasure μ] in
theorem pair_union {X : Type*} (pairs : Finset X) (E : X → Set Ω) {p : ℝ}
    (individual : ∀ x∈pairs, μ.real (E x)≤p) :
    μ.real (⋃x∈pairs,E x) ≤ pairs.card*p := by
  calc
    _ ≤ ∑x∈pairs,μ.real (E x) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑_x∈pairs,p := Finset.sum_le_sum individual
    _ = _ := by simp

end NJst
