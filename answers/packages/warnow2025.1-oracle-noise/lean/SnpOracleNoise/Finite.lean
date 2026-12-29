module
public import SnpOracleNoise.Raw
public import SnpOracleNoise.Reset
public import SnpOracleNoise.Laws
public import SnpOracleNoise.Interval
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

private lemma snp_continuous (alt : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (x : Pattern) : ContinuousAt (fun l => conditionalSnp alt tau l x) 0 := by
  have hist (r a b : Nucleotide) : Continuous (fun l => history alt tau l r a b x) := by
    unfold history
    refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    unfold kernel
    split_ifs <;> fun_prop
  have raw : Continuous (fun l => rawMass alt tau l x) :=
    continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => hist r a b
  have genuine : Continuous (fun l => genuineMass alt tau l x) := by
    unfold genuineMass
    refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · exact hist r a b
    · exact continuous_const
  exact genuine.continuousAt.div raw.continuousAt (by
    change rawMass alt tau 0 x ≠ 0
    rw [(reset_probabilities alt tau ht ht' x).1]
    norm_num)

private lemma near_reset (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (hq : 0 < distinguishingMass tau) (he : distinguishingMass tau < eta)
    (he₁ : eta ≤ 1) (x : Pattern) :
    ∀ᶠ l in nhds (0:ℝ), |conditionalSnp false tau l x - conditionalSnp true tau l x| <
      eta * (1 - min (conditionalSnp false tau l x) (conditionalSnp true tau l x)) := by
  have f := snp_continuous false tau ht ht' x
  have g := snp_continuous true tau ht ht' x
  have lo := (f.fun_sub g).abs
  have hi : ContinuousAt (fun l => eta * (1 - min (conditionalSnp false tau l x)
      (conditionalSnp true tau l x))) 0 :=
    continuousAt_const.fun_mul (continuousAt_const.fun_sub (f.inf g))
  apply lo.eventually_lt hi
  have same (p : ℝ) (hp : p < 1) : |p-p| < eta * (1 - min p p) := by
    rw [sub_self, abs_zero, min_self]
    exact mul_pos (hq.trans he) (sub_pos.mpr hp)
  rw [(reset_probabilities false tau ht ht' x).2, (reset_probabilities true tau ht ht' x).2]
  split_ifs
  · exact same _ (by nlinarith only [ht, ht'])
  · exact same _ (he.trans_le he₁)
  · rwa [min_eq_right hq.le, sub_zero, abs_of_pos hq, sub_zero, mul_one]
  · rwa [min_eq_left hq.le, zero_sub, abs_neg, abs_of_pos hq, sub_zero, mul_one]
  · exact same _ zero_lt_one

private lemma observed_parts (alt : Bool) (tau l : ℝ) (x : Pattern)
    (F : Pattern → ℝ) (p : ℝ) (hr : 0 < rawMass alt tau l x)
    (h : conditionalSnp alt tau l x + F x * (1 - conditionalSnp alt tau l x) = p) :
    observedMass alt tau l F (x,true) = rawMass alt tau l x * p ∧
    observedMass alt tau l F (x,false) = rawMass alt tau l x * (1-p) := by
  rw [← h]
  simp only [observedMass, conditionalSnp, Bool.false_eq_true, ite_true, ite_false]
  constructor <;> field_simp

private lemma matched_variation (tau l : ℝ) (f g : Pattern → ℝ)
    (hf : admissibleOracle 1 f)
    (hr : ∀ alt x, 0 < rawMass alt tau l x ∧
      0 ≤ conditionalSnp alt tau l x ∧ conditionalSnp alt tau l x ≤ 1)
    (eq : ∀ x, conditionalSnp false tau l x + f x * (1 - conditionalSnp false tau l x) =
      conditionalSnp true tau l x + g x * (1 - conditionalSnp true tau l x)) :
    tv (observedMass false tau l f) (observedMass true tau l g) =
      tv (rawMass false tau l) (rawMass true tau l) := by
  unfold tv
  rw [Fintype.sum_prod_type]
  refine congrArg (· / 2) (sum_congr rfl fun x _ => ?_)
  let p := conditionalSnp false tau l x + f x * (1 - conditionalSnp false tau l x)
  obtain ⟨pos,lo,hi⟩ := hr false x
  have p₀ : 0 ≤ p := add_nonneg lo (mul_nonneg (hf x).1 (sub_nonneg.mpr hi))
  have p₁ : 0 ≤ 1-p := by
    unfold p
    linarith only [mul_le_mul_of_nonneg_right (hf x).2 (sub_nonneg.mpr hi)]
  obtain ⟨a,b⟩ := observed_parts false tau l x f p pos rfl
  obtain ⟨c,d⟩ := observed_parts true tau l x g p (hr true x).1 (eq x).symm
  rw [Fintype.sum_bool, a, b, c, d, ← sub_mul, ← sub_mul, abs_mul, abs_mul,
    abs_of_nonneg p₀, abs_of_nonneg p₁]
  ring

theorem finite_branch_exact (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₁ : eta ≤ 1) (he : distinguishingMass tau < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda < lambda₀ →
        ∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
          tv (observedMass false tau lambda f) (observedMass true tau lambda g) =
            (1 - (1-tau)^2) * (3/8) * lambda^2 * (3-lambda^2) := by
  have hq : 0 < distinguishingMass tau := by
    unfold distinguishingMass
    exact div_pos (mul_pos ht (by linarith)) (by norm_num)
  have slack := Filter.eventually_all.mpr (near_reset tau eta ht ht' hq he he₁)
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp slack
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  intro l hl hl'
  have hs := near (y := l) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl]
    exact (lt_min_iff.mp hl').1)
  have range (alt x) : 0 < rawMass alt tau l x ∧
      0 ≤ conditionalSnp alt tau l x ∧ conditionalSnp alt tau l x ≤ 1 := by
    obtain ⟨pos,lo,hi⟩ := snp_range alt tau l ht (by linarith) hl.le (lt_min_iff.mp hl').2 x
    exact ⟨pos, div_nonneg lo pos.le, (div_le_one pos).mpr hi⟩
  have pick (x : Pattern) := (acceptance_overlap
    (range false x).2.1 (range false x).2.2 (range true x).2.1 (range true x).2.2
    (hq.trans he).le he₁).mpr (hs x).le
  choose f g spec using pick
  have hf : admissibleOracle eta f := fun x => ⟨(spec x).1,(spec x).2.1⟩
  have hg : admissibleOracle eta g := fun x => ⟨(spec x).2.2.1,(spec x).2.2.2.1⟩
  refine ⟨f,g,hf,hg,?_⟩
  exact (matched_variation tau l f g (fun x => ⟨(hf x).1,(hf x).2.trans he₁⟩)
    range (fun x => (spec x).2.2.2.2)).trans
      (raw_variation tau l ht ht' hl.le (lt_min_iff.mp hl').2.le)

theorem finite_branch_pair (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₁ : eta ≤ 1) (he : distinguishingMass tau < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda < lambda₀ →
        ∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
          tv (observedMass false tau lambda f) (observedMass true tau lambda g) ≤ 6*lambda^2 := by
  obtain ⟨r,hr,hu,exactTV⟩ := finite_branch_exact tau eta ht ht' he₁ he
  refine ⟨r,hr,hu,fun l hl hl' => ?_⟩
  obtain ⟨f,g,hf,hg,eq⟩ := exactTV l hl hl'
  refine ⟨f,g,hf,hg,?_⟩
  rw [eq]
  have h : 0 ≤ 3-l^2 := by nlinarith [hl'.trans_le hu]
  calc
    _ ≤ 1 * (3/8) * l^2 * 3 := by
      gcongr <;> linarith only [sq_nonneg tau, sq_nonneg (1-tau), sq_nonneg l]
    _ ≤ _ := by linarith only [sq_nonneg l]

end SnpOracleNoise
