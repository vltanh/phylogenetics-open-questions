module

public import LocusQuartets.SpeciesBirthRoot

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded MeasureTheory
open Root (Split)
open scoped NNReal

/-- The deadline for a bounded coalescent as a function of the time draw. -/
structure Holding where
  duration : ℝ → ℝ≥0
  positive : ∀ x, 0 < duration x
  measurable : Measurable (fun x => (duration x : ℝ))

def Holding.stop (d : Holding) (x : ℝ) := Horizon.bounded (d.duration x) (d.positive x)

variable {α : Type*} [DecidableEq α] {B : Full α}

/-- The distance from the next speciation up to the sampled duplication,
converted to coalescent units. Only the branch window has positive mass. -/
def Site.holding (s : Site B) (p : Clock B) : Holding where
  duration x := if p.quantile x < s.stop then
    Real.toNNReal ((s.stop - p.quantile x) * s.population.rate) else s.population.units
  positive x := by
    split
    next h => exact Real.toNNReal_pos.mpr (mul_pos (sub_pos.mpr h)
      (NNReal.coe_pos.mpr s.population.rate_pos))
    next => exact s.population.units_pos
  measurable := by
    simp only [apply_ite (fun y : ℝ≥0 => (y : ℝ))]
    have h := p.quantile_measurable
    apply Measurable.ite (measurableSet_lt h measurable_const) _ measurable_const
    fun_prop

theorem Site.holding_eq (s : Site B) (p : Clock B) (hr : 0 < p.rate) (hH : 0 < B.tree.height)
    {u : ℝ} (h : u ∈ Set.Ico (p.cdf s.start) (p.cdf s.stop)) :
    ((s.holding p).duration u : ℝ) = (s.stop - p.quantile u) * s.population.rate := by
  obtain ⟨_,hu⟩ := p.quantile_window hr hH h
  simp only [holding,hu,↓reduceIte,Real.coe_toNNReal _
    (mul_nonneg (sub_nonneg.mpr hu.le) s.population.rate.coe_nonneg)]

namespace Holding

private structure Regular (v : ℝ → Value) : Prop where
  full : ∀ n, Measurable (fun x => (v x).full n)
  score : ∀ n, Measurable (fun x => (v x).score n)

variable (N : Capacity) {m : ℕ} (y : Kingman.Pair m → ℝ) {v : ℝ → Value}

private theorem Regular.tick (h : Regular v) (k : ℕ) :
    Regular (fun x => (pairTick N y)^[k] (v x)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    constructor
    · intro n
      exact ((ih.full _).const_mul _).add ((ih.full _).const_mul _)
    · intro n
      simp only [pairTick,Kingman.Bounded.tick,avoid]
      exact ((((ih.full _).const_mul _).add ((ih.full _).const_mul _)).sub
        (((ih.full _).const_mul _).add ((ih.full _).const_mul _)) |>.const_mul _).add
        (((ih.score _).const_mul _).add ((ih.score _).const_mul _))

private theorem Regular.interval (h : Regular v) {τ : ℝ → ℝ≥0}
    (ht : Measurable (fun x => (τ x : ℝ))) :
    Regular (fun x => Kingman.Bounded.interval N y (τ x) (v x)) := by
  have hw (k : ℕ) : Measurable (fun x => weight N (τ x) k) := by
    unfold weight load
    fun_prop
  constructor
  · intro n
    simp only [Kingman.Bounded.interval,evolve,Kingman.Bounded.average]
    apply Measurable.tsum
    intro k
    apply (hw k).mul
    simpa only [pairTick_full] using (h.tick N y k).full n
  · intro n
    simp only [Kingman.Bounded.interval,Kingman.Bounded.average]
    exact Measurable.tsum (fun k => (hw k).mul ((h.tick N y k).score n))

private theorem Regular.add (h : Regular v) (k : ℕ) :
    Regular (fun x => addLineages k (v x)) :=
  ⟨fun n => h.full (n+k),fun n => h.score (n+k)⟩

private theorem Regular.trace (h : Regular v) (s : Kingman.Bounded.Path) :
    Regular (fun x => Kingman.Bounded.trace N y s (v x)) := by
  induction s with
  | nil => exact h
  | cons a p ih =>
    exact (ih.interval N y (τ := fun _ => a.duration) measurable_const).add a.arrivals

variable (d : Holding) (u : Split)

private theorem crown_regular (c : Crown) :
    Regular (fun x => crown N u (d.stop x) c) := by
  have h (k : ℕ) : Regular (fun x => finish N u k (d.stop x)) := by
    have hc : Regular (fun _ => terminal true) :=
      ⟨fun _ => measurable_const,fun _ => measurable_const⟩
    exact hc.interval N (reward (m := k) u) d.measurable
  cases c with
  | triple p => exact (h 3).trace N (reward u) p
  | balanced p => exact (h 4).trace N (reward u) p
  | sequential a k b =>
    exact (((h 4).trace N (reward u) b).add (k+1)).trace N (reward u) a

private theorem limbs_regular (s : Schedule) :
    Regular (fun x => limbs N u s.left s.right (crown N u (d.stop x) s.above)) := by
  have h := crown_regular N d u s.above
  have right_reg : Regular (fun x => right N u s.right (crown N u (d.stop x) s.above)) :=
    ⟨fun n => ((h.add n).trace N (reward (m := 2) u) s.right.path).full s.right.initial,
      fun n => ((h.add n).trace N (reward (m := 2) u) s.right.path).score s.right.initial⟩
  exact right_reg.trace N (reward (m := 2) u) s.left.path

theorem mass_measurable (E : Numbering) (s : Schedule) :
    Measurable (fun x => mass E (d.stop x) s) := by
  simp only [mass_eq E _ _ .xz]
  exact (limbs_regular s.capacity d .xz s).full _

theorem weighted_measurable (E : Numbering) (s : Schedule) :
    Measurable (fun x => weighted E (d.stop x) s u) := by
  simp only [weighted_eq]
  exact (limbs_regular s.capacity d u s).score _

theorem posterior_measurable {t : Tree α} {M : Finset α} (hv : t.Valid)
    (hm : t.count M = 3 ∨ t.count M = 4) (E : Numbering) (i : (t.inputs M hv).space) :
    Measurable (fun x => (Tree.conditionedInputs hv hm E (d.stop x)).prob i) := by
  unfold Tree.conditionedInputs Draw.posterior Draw.mean
  apply Measurable.div
  · exact (d.mass_measurable _ _).const_mul _
  · apply Finset.measurable_fun_sum
    intro j _
    exact (d.mass_measurable _ _).const_mul _

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem conditional_integrable (E : Numbering) (s : Schedule) {u : Split} (hu : u ≠ .xy)
    (F : ℝ → ℝ) : Integrable (fun x => conditional E (d.stop x) s u F) μ := by
  have hs : Integrable (fun x => signal E (d.stop x) s u) μ := by
    refine Integrable.of_bound ((d.weighted_measurable u E s).div
      (d.mass_measurable E s)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (signal_nonneg E (d.stop x) s hu),signal,
      div_le_iff₀ (mass_pos E _ s),one_mul]
    exact weighted_le_mass _ _ _ hu
  simp only [conditional_law _ _ _ hu]
  exact (hs.mul_const _).add (((integrable_const (1:ℝ)).sub hs).mul_const _)

theorem shared_integrable (a : SharedBirth) (agg : Bool) (F : ℝ → ℝ) :
    Integrable (fun x => ({a with deadline := d.stop x}).run agg F) μ := by
  simp only [SharedBirth.run]
  apply Integrable.div_const
  generalize Root.histories (Root.size a.m - 1) a.m = L
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Integrable.add _ ih
    apply Integrable.const_mul
    simp only [SharedBirth.atTree]
    split
    · exact d.conditional_integrable μ _ _ a.alternative _
    · exact integrable_const _

end Holding
end LocusQuartets.Species
