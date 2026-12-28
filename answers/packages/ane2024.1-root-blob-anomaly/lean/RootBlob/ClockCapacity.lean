module

public import RootBlob.ClockMixture
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace RootBlob.Coalescent

variable {α : Type}

def clockLinear (α : Type) (C : ℕ) : Module.End ℤ (List (Tree α) → ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := clockOperator C
    map_zero' := by
      funext forest
      simp [clockOperator, orderedGenerator]
    map_add' := by
      intro f g
      funext forest
      simp only [clockOperator, orderedGenerator, Pi.add_apply, add_sub_add_comm,
        List.sum_map_add, mul_add]
      abel }

theorem clockLinear_pow (C k : ℕ) (f : List (Tree α) → ℤ) :
    (clockLinear α C ^ k) f = clockIterate C k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    rfl

theorem clockLinear_add (C d : ℕ) :
    clockLinear α (C + d) = clockLinear α C + ↑d := by
  ext f forest
  rw [LinearMap.add_apply, natCast_apply_eq_smul]
  change clockOperator _ f _ = clockOperator _ f _ + _
  simp only [clockOperator, Nat.cast_add, Pi.smul_apply, nsmul_eq_mul]
  ring

theorem clockLinear_binomial (C d k : ℕ) (f : List (Tree α) → ℤ)
    (forest : List (Tree α)) :
    clockIterate (C + d) k f forest =
      ∑ j ∈ Finset.range (k + 1), clockIterate C j f forest * (d : ℤ) ^ (k - j) * k.choose j := by
  rw [← clockLinear_pow, clockLinear_add, (Nat.commute_cast _ _).add_pow,
    LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_pow, mul_apply_eq_comp, natCast_apply_eq_smul,
    mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, map_nsmul, clockLinear_pow]
  simp only [Pi.smul_apply]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

theorem clockIterate_count (N k : ℕ) (event : List (Tree α) → Bool)
    (forest : List (Tree α)) (hf : forest.length ≤ N) :
    clockIterate (clockCapacity N) k (fun x => if event x then 1 else 0) forest =
      ((clockOutcomes N k forest).countP event : ℤ) := by
  rw [clockCapacity, ← clockOutcomes_sum N k _ forest hf, sum_indicator_int]

theorem history_binomial (N M k d : ℕ) (hd : clockCapacity M = clockCapacity N + d)
    (event : List (Tree α) → Bool) (forest : List (Tree α))
    (hf : forest.length ≤ N) (hf' : forest.length ≤ M) :
    ((clockOutcomes M k forest).countP event : ℝ) =
      ∑ j ∈ Finset.range (k + 1), ((clockOutcomes N j forest).countP event : ℝ) *
        (d : ℝ) ^ (k - j) * k.choose j := by
  have h := clockIterate_count M k event forest hf'
  rw [hd, clockLinear_binomial] at h
  simp_rw [fun j => clockIterate_count N j event forest hf] at h
  exact_mod_cast h.symm

theorem normalized_term (N k : ℕ) (hN : 2 ≤ N) (t : ℝ)
    (event : List (Tree α) → Bool) (forest : List (Tree α)) :
    poissonClockWeight N t k * clockProbability N k event forest =
      Real.exp (-((clockCapacity N : ℝ) * (t / 2))) * (t / 2) ^ k / k.factorial *
        ((clockOutcomes N k forest).countP event : ℝ) := by
  have h : 0 < (clockCapacity N : ℝ) := Nat.cast_pos.mpr (clockCapacity_pos N hN)
  unfold poissonClockWeight clockProbability
  rw [mul_div_assoc (clockCapacity N : ℝ) t 2, mul_pow]
  field_simp

theorem extra_slots_term (C d : ℕ) (x A : ℝ) (k j : ℕ) (hj : j ≤ k) :
    Real.exp (-(((C : ℝ) + d) * x)) * x ^ k / k.factorial *
      (A * (d : ℝ) ^ (k - j) * k.choose j) =
      Real.exp (-((C : ℝ) * x)) * x ^ j / j.factorial * A *
        (Real.exp (-((d : ℝ) * x)) * ((d : ℝ) * x) ^ (k - j) / (k - j).factorial) := by
  have hfac : (k.choose j : ℝ) * j.factorial * (k - j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hp : x ^ k = x ^ j * x ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  rw [add_mul, neg_add, Real.exp_add, hp, mul_pow]
  field_simp
  rw [← hfac]
  ring

/-- The coefficient for capacity `M` is the convolution of the coefficient
for `N` and an independent Poisson count of additional silent ticks. -/
theorem poisson_convolution (N M d : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hd : clockCapacity M = clockCapacity N + d) (t : ℝ)
    (event : List (Tree α) → Bool) (forest : List (Tree α))
    (hf : forest.length ≤ N) (hf' : forest.length ≤ M) (k : ℕ) :
    poissonClockWeight M t k * clockProbability M k event forest =
      ∑ j ∈ Finset.range (k + 1),
        poissonClockWeight N t j * clockProbability N j event forest *
        (Real.exp (-((d : ℝ) * (t / 2))) *
          ((d : ℝ) * (t / 2)) ^ (k - j) / (k - j).factorial) := by
  rw [normalized_term M k hM, history_binomial N M k d hd event forest hf hf',
    hd, Nat.cast_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [normalized_term N j hN]
  exact extra_slots_term _ _ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem capacity_mono (N M : ℕ) (hN : 2 ≤ N) (hNM : N ≤ M)
    (t : ℝ) (ht : 0 ≤ t) (event : List (Tree α) → Bool) (forest : List (Tree α))
    (hf : forest.length ≤ N) :
    poissonClockProbability N t event forest = poissonClockProbability M t event forest := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (show clockCapacity N ≤ clockCapacity M from Nat.mul_le_mul hNM (Nat.sub_le_sub_right hNM 1))
  let x := (d : ℝ) * (t / 2)
  have hx : 0 ≤ x := by unfold x; positivity
  let g := fun k : ℕ => Real.exp (-x) * x ^ k / k.factorial
  have hg : HasSum g 1 := ProbabilityTheory.hasSum_one_poissonMeasure ⟨x, hx⟩
  have H := poissonClockProbability_summable N hN t ht event forest hf
  have Hp : 0 ≤ fun k => poissonClockWeight N t k * clockProbability N k event forest :=
    fun k => mul_nonneg (poissonClockWeight_nonneg N k t ht) (clockProbability_nonneg _ _ _ _)
  have Hq : 0 ≤ g := fun k => by dsimp [g]; positivity
  unfold poissonClockProbability
  rw [← mul_one (∑' k, poissonClockWeight N t k * clockProbability N k event forest),
    ← hg.tsum_eq, H.tsum_mul_tsum_eq_tsum_sum_range hg.summable
      (H.mul_of_nonneg hg.summable Hp Hq)]
  exact tsum_congr fun k =>
    (poisson_convolution N M d hN (hN.trans hNM) hd t event forest hf (hf.trans hNM) k).symm

/-- `thm:capacity` The continuous-time event probability is independent of admissible capacity. -/
theorem capacity_independent (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (t : ℝ) (ht : 0 ≤ t) (event : List (Tree α) → Bool) (forest : List (Tree α))
    (hf : forest.length ≤ N) (hf' : forest.length ≤ M) :
    poissonClockProbability N t event forest = poissonClockProbability M t event forest := by
  rcases le_total N M with h | h
  · exact capacity_mono N M hN h t ht event forest hf
  · exact (capacity_mono M N hM h t ht event forest hf').symm

/-- `thm:capacity` Pruning permits different capacities before and after restriction. -/
theorem poisson_pruning_any_capacity (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (t : ℝ) (ht : 0 ≤ t) (keep : α → Bool) (event : List (Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (Tree α)) (hf : forest.length ≤ N) (hf' : (forestPrune keep forest).length ≤ M) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability M t event (forestPrune keep forest) := by
  rw [poissonClockProbability_pruning N t keep event hperm forest hf]
  exact capacity_independent N M hN hM t ht event _
    ((List.length_filterMap_le (prune keep) forest).trans hf) hf'

end RootBlob.Coalescent
