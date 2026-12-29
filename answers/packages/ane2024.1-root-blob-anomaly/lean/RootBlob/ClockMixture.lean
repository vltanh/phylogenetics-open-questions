module

public import RootBlob.ClockMixtureDefs
public import RootBlob.CoalescentDynamics
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

namespace RootBlob.Coalescent

theorem clockCapacity_pos (N : Nat) (hN : 2 ≤ N) : 0 < clockCapacity N := by
  unfold clockCapacity
  exact Nat.mul_pos (by omega) (by omega)

theorem clockProbability_nonneg {α : Type} (N k : Nat)
    (event : List (Tree α) → Bool) (forest : List (Tree α)) :
    0 ≤ clockProbability N k event forest := by
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- `thm:clocks` A positive capacity bounds each normalized frequency by one. -/
theorem clockProbability_le_one {α : Type} (N k : Nat) (hN : 2 ≤ N)
    (event : List (Tree α) → Bool) (forest : List (Tree α))
    (hforest : forest.length ≤ N) : clockProbability N k event forest ≤ 1 := by
  have hC : (0 : ℝ) < (clockCapacity N : ℝ) := Nat.cast_pos.mpr (clockCapacity_pos N hN)
  have hcount : (clockOutcomes N k forest).countP event ≤
      (clockOutcomes N k forest).length := List.countP_le_length
  rw [clockOutcomes_length N k forest hforest] at hcount
  have hcount' : ((clockOutcomes N k forest).countP event : ℝ) ≤
      (clockCapacity N : ℝ) ^ k := by
    simpa only [Nat.cast_pow, clockCapacity] using (Nat.cast_le (α := ℝ)).mpr hcount
  exact (div_le_one (pow_pos hC k)).mpr hcount'

/-- `thm:clocks` The normalized event identities hold at each history length. -/
theorem clockProbability_pruning {α : Type} (N k : Nat) (keep : α → Bool)
    (event : List (Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (Tree α)) (hforest : forest.length ≤ N) :
    clockProbability N k (fun xs => event (forestPrune keep xs)) forest =
      clockProbability N k event (forestPrune keep forest) := by
  unfold clockProbability
  rw [clockOutcomes_countP_pruning N k keep event hperm forest hforest]

theorem poissonClockWeight_nonneg (N k : Nat) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ poissonClockWeight N t k := by
  unfold poissonClockWeight
  apply div_nonneg
  · exact mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) (by norm_num)) k)
  · exact Nat.cast_nonneg _

/-- `thm:poisson` The capacity-scaled Poisson series sums to one. -/
theorem poissonClockWeight_hasSum (N : Nat) (t : ℝ) (ht : 0 ≤ t) :
    HasSum (poissonClockWeight N t) 1 := by
  let r : NNReal := NNReal.mk ((clockCapacity N : ℝ) * t / 2)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) (by norm_num))
  have hr : (r : ℝ) = (clockCapacity N : ℝ) * t / 2 := NNReal.coe_mk _ _
  have h := ProbabilityTheory.hasSum_one_poissonMeasure r
  rw [hr] at h
  unfold poissonClockWeight
  exact h

/-- `thm:poisson` A probability mass majorant gives convergence of the event series. -/
theorem poissonClockProbability_summable {α : Type} (N : Nat) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (event : List (Tree α) → Bool)
    (forest : List (Tree α)) (hforest : forest.length ≤ N) :
    Summable (fun k => poissonClockWeight N t k * clockProbability N k event forest) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (poissonClockWeight_nonneg N k t ht)
      (clockProbability_nonneg N k event forest))
    (fun k => mul_le_of_le_one_right (poissonClockWeight_nonneg N k t ht)
      (clockProbability_le_one N k hN event forest hforest))
    (poissonClockWeight_hasSum N t ht).summable

theorem poissonClockProbability_nonneg {α : Type} (N : Nat)
    (t : ℝ) (ht : 0 ≤ t) (event : List (Tree α) → Bool)
    (forest : List (Tree α)) : 0 ≤ poissonClockProbability N t event forest := by
  exact tsum_nonneg (fun k => mul_nonneg (poissonClockWeight_nonneg N k t ht)
    (clockProbability_nonneg N k event forest))

theorem poissonClockProbability_le_one {α : Type} (N : Nat) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (event : List (Tree α) → Bool)
    (forest : List (Tree α)) (hforest : forest.length ≤ N) :
    poissonClockProbability N t event forest ≤ 1 := by
  have hweight := poissonClockWeight_hasSum N t ht
  calc
    poissonClockProbability N t event forest ≤ ∑' k, poissonClockWeight N t k :=
      Summable.tsum_le_tsum
        (fun k => mul_le_of_le_one_right (poissonClockWeight_nonneg N k t ht)
          (clockProbability_le_one N k hN event forest hforest))
        (poissonClockProbability_summable N hN t ht event forest hforest) hweight.summable
    _ = 1 := hweight.tsum_eq

/-- `thm:poisson` The pruning identity holds termwise in the common-capacity series. -/
theorem poissonClockProbability_pruning {α : Type} (N : Nat) (t : ℝ)
    (keep : α → Bool) (event : List (Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (Tree α)) (hforest : forest.length ≤ N) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability N t event (forestPrune keep forest) := by
  unfold poissonClockProbability
  apply tsum_congr
  intro k
  rw [clockProbability_pruning N k keep event hperm forest hforest]

end RootBlob.Coalescent
