module

public import AggregateSplits.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

def flipOn (S : Finset E) (z : E → ℝ) (i : E) : ℝ := if i ∈ S then -z i else z i

theorem flip_preserve (S : Finset E) :
    MeasurePreserving (flipOn S) (gaussianScores E) (gaussianScores E) := by
  let f := fun i : E => if i ∈ S then (fun x : ℝ => -x) else id
  have hm (i : E) : Measurable (f i) := by unfold f; split <;> fun_prop
  have he : flipOn S = fun z i => f i (z i) := by ext z i; by_cases h : i ∈ S <;> simp [flipOn,f,h]
  rw [he]
  refine ⟨Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  unfold gaussianScores
  rw [Measure.pi_map_pi (f := f) (fun i => (hm i).aemeasurable)]
  congr 1
  ext1 i
  unfold f
  split <;> simp [stdNormal, gaussianReal_map_neg]

theorem sign_sum (z : E → ℝ) (S : Finset E) :
    ∑ i, w (flipOn S z i) = ∑ i ∈ symmDiff (univ.filter (fun i => 0 < z i)) S, z i ^ 2 := by
  let P := symmDiff (univ.filter (fun i => 0 < z i)) S
  have he : ∑ i ∈ P, z i ^ 2 = ∑ i, if i ∈ P then z i ^ 2 else 0 := by
    rw [sum_ite_mem, univ_inter]
  refine Eq.trans ?_ he.symm
  apply sum_congr rfl
  intro i _
  by_cases h : 0 < z i
  · by_cases s : i ∈ S <;>
      simp [w, flipOn, h, s, P, mem_symmDiff, max_eq_right h.le, max_eq_left (neg_nonpos.mpr h.le)]
  · by_cases s : i ∈ S <;> have hn := le_of_not_gt h <;>
      simp [w, flipOn, h, s, P, mem_symmDiff, max_eq_left hn, max_eq_right (neg_nonneg.mpr hn)]

omit [DecidableEq E] in
theorem sum_prob {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (B : ι → Set Ω) (hm : ∀ i, MeasurableSet (B i)) :
    ∑ i, prob ν (B i) = ∫ z, ∑ i, (B i).indicator (1 : Ω → ℝ) z ∂ν := by
  rw [integral_finsetSum _ (fun i _ =>
    (show Integrable (1 : Ω → ℝ) ν from integrable_const _).indicator (hm i))]
  exact sum_congr rfl fun i _ => (integral_indicator_one (hm i)).symm

theorem sign_average (A : Set ℝ) (hA : MeasurableSet A) :
    ∑ S : Finset E, prob (gaussianScores E) {z | (∑ i, w (flipOn S z i)) ∈ A} =
      ∑ S : Finset E, prob (gaussianScores E) {z | (∑ i ∈ S, z i ^ 2) ∈ A} := by
  rw [sum_prob (gaussianScores E) (fun S : Finset E => {z | (∑ i, w (flipOn S z i)) ∈ A}) (fun S => hA.preimage (show Measurable (fun z => ∑ i, w (flipOn S z i)) from
        (show Measurable (fun y : E → ℝ => ∑ i, w (y i)) by fun_prop).comp (flip_preserve S).measurable)),
      sum_prob (gaussianScores E) (fun S : Finset E => {z | (∑ i ∈ S, (z i)^2) ∈ A}) (fun S => hA.preimage (show Measurable (fun z : E → ℝ => ∑ i ∈ S, (z i)^2)
        by fun_prop))]
  apply integral_congr_ae
  filter_upwards with z
  refine Fintype.sum_equiv (symmDiff_right_involutive (univ.filter fun i => 0 < z i)).toPerm
    _ _ fun S => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, sign_sum]
  rfl

theorem subsets_by_size (q : ℕ) (f : ℕ → ℝ) :
    ∑ S : Finset (Fin q), f S.card = ∑ j ∈ range (q+1), (q.choose j : ℝ) * f j := by
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _ ∈ powersetCard j (univ : Finset (Fin q)), f j :=
      sum_congr rfl fun S hs => congrArg f (mem_powersetCard.mp hs).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

theorem gaussian_mixture (q : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    prob (positiveSquareLaw q) A =
      ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ) / (2 : ℝ)^q * prob (chiSquare j) A := by
  have hl (S : Finset (Fin q)) : prob (gaussianScores (Fin q))
      {z | (∑ i, w (flipOn S z i)) ∈ A} = prob (positiveSquareLaw q) A := by
    rw [prob, prob, positiveSquareLaw, Measure.map_apply (by fun_prop) hA]
    exact congrArg ENNReal.toReal ((flip_preserve S).measure_preimage
      (hA.preimage (show Measurable (fun y : Fin q → ℝ => ∑ i, w (y i)) by fun_prop)).nullMeasurableSet)
  have hr (S : Finset (Fin q)) : prob (gaussianScores (Fin q))
      {z | (∑ i ∈ S, (z i)^2) ∈ A} = prob (chiSquare S.card) A := by
    rw [prob, prob, chiSquare, ← subset_law S (fun x => x^2) (by fun_prop),
      Measure.map_apply (by fun_prop) hA]
    rfl
  have he := sign_average (E := Fin q) A hA
  simp_rw [hl, hr] at he
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, subsets_by_size q (fun j => prob (chiSquare j) A)] at he
  apply mul_left_cancel₀ (show (2:ℝ)^q ≠ 0 by positivity)
  rw [he, mul_sum]
  exact sum_congr rfl fun _ _ => by field_simp

end AggregateSplits
