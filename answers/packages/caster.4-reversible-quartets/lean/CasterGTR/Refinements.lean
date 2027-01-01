module

public import CasterGTR.Patterns
public import CasterGTR.RepeatedBasis
import Caster.Foundations.SiteLawAux
import Mathlib.Analysis.Matrix.Normed

/-!
# Binary resolutions of a three-way species divergence

A sample records the random split and substitution lengths at each
resolution. Its mean is the expected score on the observed pattern.
-/

@[expose] public noncomputable section

open Filter Topology Finset MeasureTheory Phylogenetics Caster
open scoped Matrix.Norms.Operator

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

theorem pattern_continuous (π : α → ℝ) (Q : Matrix α α ℝ) (W : Pattern α → ℝ) (q : Fin 3) :
    Continuous fun p : (Leaves → ℝ) × ℝ => patternMean π Q W q p.1 p.2 := by
  have hc (i j : α) : Continuous (fun t => transition Q t i j) := by
    have he : Continuous fun t : ℝ => NormedSpace.exp (t • Q) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (continuous_apply j).comp ((continuous_apply i).comp he)
  unfold patternMean cons_quartetMean quartetPatternProb
  fun_prop

theorem pattern_bounded (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (W : Pattern α → ℝ) (q : Fin 3) {s : Leaves → ℝ} (hs : ∀ i, 0 ≤ s i)
    {x : ℝ} (hx : 0 ≤ x) :
    |patternMean π Q W q s x| ≤ ∑ z, |W z| := by
  let p := quartetPatternProb π Q (s 0) (s (mate 0 q)) (s (mate 0 (q+1))) (s (mate 0 (q+2))) x
  let B := ∑ z, |W z|
  have hp (i j k l : α) : 0 ≤ p i j k l :=
    cons_quartetPatternProb_nonneg (fun a => (hπ a).le) hQ (hs _) (hs _) (hs _) (hs _) hx i j k l
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, p i j k l = 1 :=
    cons_quartetPatternProb_sum hn hQ _ _ _ _ _
  change |∑ i, ∑ j, ∑ k, ∑ l, p i j k l * inOrder W q i j k l| ≤ B
  have hB (z : Pattern α) : |W z| ≤ B :=
    single_le_sum (f := fun z => |W z|) (fun _ _ => abs_nonneg _) (mem_univ z)
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, p i j k l * B := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (hp i j k l)]
      exact mul_le_mul_of_nonneg_left (hB _) (hp i j k l)
    _ = B := by simp_rw [← sum_mul, h1, one_mul]

theorem star_eq (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q)
    (W : Pattern α → ℝ) (s : Leaves → ℝ) (q : Fin 3) :
    patternMean π Q W q s 0 = patternMean π Q W 0 s 0 := by
  obtain ⟨b, rate, hm⟩ := eigenbasis hπ hr
  rw [spectral_expansion hm]
  refine sum_congr rfl fun m _ => ?_
  have h0 : internal (joint π Q) b m 0 q = internal (joint π Q) b m 0 0 := by
    unfold internal joint
    simp only [siteLaw_transition_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun i _ => ?_
    fin_cases q <;> simp [mate, mul_left_comm, mul_comm]
  rw [h0]

/-- The unrooted gene tree in substitution units. -/
structure Gene where
  split : Fin 3
  tips : Leaves → ℝ
  edge : ℝ
  tips_nonneg : ∀ i, 0 ≤ tips i
  edge_pos : 0 < edge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The conditional genealogy on a sequence of binary resolutions. -/
structure Sample (Ω : Type*) [MeasurableSpace Ω] where
  gene : ℕ → Ω → Gene
  measurable_split : ∀ n, Measurable fun a => (gene n a).split
  measurable_tips : ∀ n, Measurable fun a => (gene n a).tips
  measurable_edge : ∀ n, Measurable fun a => (gene n a).edge

def Sample.mean (G : Sample Ω) (μ : Measure Ω) (D : Contrast) (n : ℕ) : ℝ :=
  ∫ a, D (G.gene n a).split (G.gene n a).tips (G.gene n a).edge ∂μ

theorem measurable_eval (F : Contrast)
    (h : ∀ q, Continuous fun p : (Leaves → ℝ) × ℝ => F q p.1 p.2)
    (G : Sample Ω) (n : ℕ) :
    Measurable (fun a => F (G.gene n a).split (G.gene n a).tips (G.gene n a).edge) := by
  have hh : Measurable (fun p : Fin 3 × (Leaves → ℝ) × ℝ => F p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right fun r => (h r).measurable
  exact hh.comp ((G.measurable_split n).prodMk
      ((G.measurable_tips n).prodMk (G.measurable_edge n)))

def oriented (b : Bool) (y : ℝ) := if b then y else -y

end CasterGTR
