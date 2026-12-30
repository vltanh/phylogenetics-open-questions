module

public import OrientedBlocks.Stages
public import OrientedBlocks.Kernel

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {em : Emissions σ} {b : Parameters} {z w : ℝ} {count : Mass}

theorem empty_sum (z w : ℝ) : HasWeight (emptyWeight (σ := σ)) z w 1 := by
  refine ⟨fun _ => ite_nonneg zero_le_one le_rfl,
    (hasSum_ite_eq (([],[]) : WordPair σ) (1:ℝ)).congr_fun ?_⟩
  rintro ⟨_|_,_|_⟩ <;> simp [weighted,emptyWeight]

theorem cycle_sum [Fintype σ] (hb : valid b) (he : validEmissions em)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    HasWeight (cycleWeight b em) z w (lengthKernel b z w) :=
  convolve_weight hz.1 hw.1 (convolve_weight hz.1 hw.1 (ancestor_sum hb he hz hw)
    (first_sum hb he hz)) (second_sum hb he hw)

/-- `lem:sum` The weighted mass after a fixed count is a power of the cycle generating function. -/
theorem repeat_sum [Fintype σ] (hb : valid b) (he : validEmissions em)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    HasWeight (repeatedCycles (cycleWeight b em) n) z w ((lengthKernel b z w)^n) := by
  induction n with
  | zero => rw [repeatedCycles,pow_zero]; exact empty_sum z w
  | succ n h =>
    rw [repeatedCycles,pow_succ]
    exact convolve_weight hz.1 hw.1 h (cycle_sum hb he hz hw)

theorem kernel_one (hb : valid b) : lengthKernel b 1 1 = 1 := by
  simp only [lengthKernel,one_mul,pgf_one hb.2.1.1,pgf_one hb.2.2.1]
  ring

theorem weighted_one (f : WordPair σ → ℝ) : weighted f 1 1 = f := by
  funext p
  simp [weighted]

theorem repeat_prob [Fintype σ] (hb : valid b) (he : validEmissions em) (n : ℕ) :
    HasSum (repeatedCycles (cycleWeight b em) n) 1 := by
  simpa [weighted_one,kernel_one hb] using
    (repeat_sum hb he (z := 1) (w := 1) (by simp) (by simp) n).2

theorem repeat_range [Fintype σ] (hb : valid b) (he : validEmissions em) (n : ℕ)
    (p : WordPair σ) : repeatedCycles (cycleWeight b em) n p ∈ Set.Icc (0:ℝ) 1 := by
  have hn := (repeat_sum hb he (z := 1) (w := 1) (by simp) (by simp) n).1
  have h := repeat_prob hb he n
  exact ⟨hn p,(h.summable.le_tsum p fun i _ => hn i).trans h.tsum_eq.le⟩

theorem likelihood_sum [Fintype σ] (hc : probabilityMass count)
    (hb : valid b) (he : validEmissions em) (p : WordPair σ) :
    HasSum (fun n => count n * repeatedCycles (cycleWeight b em) n p)
      (likelihood count b em p) :=
  (Summable.of_nonneg_of_le (fun n => mul_nonneg (hc.1 n) (repeat_range hb he n p).1)
    (fun n => mul_le_of_le_one_right (hc.1 n) (repeat_range hb he n p).2) hc.2.1).hasSum

theorem length_sum [Fintype σ] (hc : probabilityMass count) (hb : valid b)
    (he : validEmissions em) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    HasWeight (likelihood count b em) z w (lengthPgf count b z w) := by
  have hs := repeat_sum hb he hz hw
  have hn (n p) := mul_nonneg (hc.1 n) (weighted_nonneg (hs n).1 hz.1 hw.1 p)
  refine ⟨fun p => tsum_nonneg (fun n => mul_nonneg (hc.1 n) ((hs n).1 p)),
    (mix_sum hn (fun n => (hs n).2.mul_left (count n))
      (pgf_sum hc (length_range hb hz hw))).congr_fun ?_⟩
  intro p
  simp_rw [weighted,likelihood,←tsum_mul_right,mul_assoc]

/-- `lem:sum` The word-pair likelihood is a probability law. -/
theorem likelihood_prob [Fintype σ] (hc : probabilityMass count) (hb : valid b)
    (he : validEmissions em) : HasSum (likelihood count b em) 1 := by
  simpa [weighted_one,lengthPgf,kernel_one hb,pgf_one hc] using
    (length_sum hc hb he (z := 1) (w := 1) (by simp) (by simp)).2

/-- `lem:sum` The observed length generating function composes the count and cycle functions. -/
theorem length_pgf {σ : Type} [Fintype σ] (count : Mass) (hc : probabilityMass count)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em)
    (z w : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    observedPgf count b em z w = lengthPgf count b z w := by
  exact (length_sum hc hb he hz hw).2.tsum_eq
end OrientedBlocks
