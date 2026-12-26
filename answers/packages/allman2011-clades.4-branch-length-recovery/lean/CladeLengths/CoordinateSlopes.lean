import CladeLengths.LocalSlopes
import CladeLengths.RawRecovery

namespace CladeLengths
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fill_config_recover (j : ι) (b : ι → Bool) :
    fillConfig j (fun i => b i) (b j) = b := by
  funext i
  by_cases h : i = j <;> simp [fillConfig, h]

theorem fill_config_update (j : ι) (c : {i : ι // i ≠ j} → Bool) :
    Function.update (fillConfig j c false) j true = fillConfig j c true := by
  funext i
  by_cases h : i = j <;> simp [fillConfig, h, Function.update_of_ne]

theorem sum_configs_split (j : ι) (f : (ι → Bool) → ℝ) :
    (∑ b, f b) = ∑ c : {i : ι // i ≠ j} → Bool,
      (f (fillConfig j c true) + f (fillConfig j c false)) := by
  calc
    (∑ b, f b) = ∑ p : Bool × ({i : ι // i ≠ j} → Bool), f (fillConfig j p.2 p.1) := by
      apply Fintype.sum_equiv (Equiv.funSplitAt j Bool)
      intro b
      change f b = f (fillConfig j (fun i => b i) (b j))
      rw [fill_config_recover]
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]

theorem bernoulli_fill_update (x : ι → ℝ) (j : ι) (u : ℝ)
    (c : {i : ι // i ≠ j} → Bool) (v : Bool) :
    bernoulli (Function.update x j u) (fillConfig j c v) =
      (if v then u else 1 - u) * bernoulli (fun i : {i : ι // i ≠ j} => x i) c := by
  unfold bernoulli
  have hself : fillConfig j c v j = v := by simp [fillConfig]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, hself, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro i _
  simp [fillConfig, i.property, Function.update_of_ne i.property]

theorem bernoulli_extension_difference (f : (ι → Bool) → ℝ) (x : ι → ℝ)
    (j : ι) (a b : ℝ) :
    (∑ z, f z * bernoulli (Function.update x j b) z) -
      (∑ z, f z * bernoulli (Function.update x j a) z) =
      (b - a) * ∑ c : {i : ι // i ≠ j} → Bool,
        (f (fillConfig j c true) - f (fillConfig j c false)) *
          bernoulli (fun i : {i : ι // i ≠ j} => x i) c := by
  rw [sum_configs_split j, sum_configs_split j, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [bernoulli_fill_update, Bool.false_eq_true, ↓reduceIte]
  ring

theorem subset_coordinate_increase (s : ℕ) (hs : 1 ≤ s) (I : Finset ι)
    (j : ι) (hj : j ∈ I) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (a b : ℝ) (hab : a ≤ b) :
    recoveryConstant (Fintype.card ι) s * (b - a) ≤
      subsetDeletion s I (Function.update x j b) - subsetDeletion s I (Function.update x j a) := by
  rw [subset_deletion_expectation, subset_deletion_expectation,
    bernoulli_extension_difference]
  have hm (c : {i : ι // i ≠ j} → Bool) :
      0 ≤ bernoulli (fun i : {i : ι // i ≠ j} => x i) c :=
    bernoulli_nonneg (ι := {i : ι // i ≠ j}) (fun i => x i.val) (fun i => hx i.val) c
  have hv (c : {i : ι // i ≠ j} → Bool) :
      recoveryConstant (Fintype.card ι) s ≤
        subsetVertex s I (fillConfig j c true) - subsetVertex s I (fillConfig j c false) := by
    have h := subset_vertex_inside s hs I j hj (fillConfig j c false) (by simp [fillConfig])
    simpa only [fill_config_update] using h
  have hmean : recoveryConstant (Fintype.card ι) s ≤
      ∑ c : {i : ι // i ≠ j} → Bool,
        (subsetVertex s I (fillConfig j c true) - subsetVertex s I (fillConfig j c false)) *
          bernoulli (fun i : {i : ι // i ≠ j} => x i) c := by
    calc
      recoveryConstant (Fintype.card ι) s =
          ∑ c : {i : ι // i ≠ j} → Bool, recoveryConstant (Fintype.card ι) s *
            bernoulli (fun i : {i : ι // i ≠ j} => x i) c := by
        rw [← mul_sum, bernoulli_total, mul_one]
      _ ≤ _ := sum_le_sum (fun c _ => mul_le_mul_of_nonneg_right (hv c) (hm c))
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hab)

theorem subset_coordinate_decrease (s : ℕ) (hs : 1 ≤ s) (I : Finset ι)
    (j : ι) (hj : j ∉ I) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (a b : ℝ) (hab : a ≤ b) :
    subsetDeletion s I (Function.update x j b) ≤ subsetDeletion s I (Function.update x j a) := by
  apply sub_nonpos.mp
  rw [subset_deletion_expectation, subset_deletion_expectation,
    bernoulli_extension_difference]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
  apply sum_nonpos
  intro c _
  have hm : 0 ≤ bernoulli (fun i : {i : ι // i ≠ j} => x i) c :=
    bernoulli_nonneg (ι := {i : ι // i ≠ j}) (fun i => x i.val) (fun i => hx i.val) c
  have hv := subset_vertex_outside s hs I j hj (fillConfig j c false) (by simp [fillConfig])
  rw [fill_config_update] at hv
  exact mul_nonpos_of_nonpos_of_nonneg hv hm

theorem raw_deletion_increasing_slopes (s : ℕ) (hs : 1 ≤ s) :
    IncreasingSubsetSlope (rawDeletion s : (ι → ℝ) → ι → ℝ)
      (recoveryConstant (Fintype.card ι) s) := by
  intro I j z hz a b _ hab _ hj
  exact subset_coordinate_increase s hs I j hj z hz a b hab

theorem raw_deletion_decreasing_slopes (s : ℕ) (hs : 1 ≤ s) :
    DecreasingComplementSlope (rawDeletion s : (ι → ℝ) → ι → ℝ) := by
  intro I j z hz a b _ hab _ hj
  exact subset_coordinate_decrease s hs I j hj z hz a b hab

/-- The main theorem: r raw complement-clade probabilities identify all
r split probabilities on the entire closed cube, with a global bound. -/
theorem raw_deletion_l1_inverse (s : ℕ) (hs : 1 ≤ s) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    recoveryConstant (Fintype.card ι) s * (∑ i, |x i - y i|) ≤
      ∑ i, |rawDeletion s x i - rawDeletion s y i| := by
  exact subset_slopes_l1_inverse (rawDeletion s) (recoveryConstant (Fintype.card ι) s)
    (raw_deletion_increasing_slopes s hs) (raw_deletion_decreasing_slopes s hs) x y hx hy

theorem raw_deletion_injective (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (heq : rawDeletion s x = rawDeletion s y) : x = y := by
  exact subset_slopes_injective (rawDeletion s) (recoveryConstant (Fintype.card ι) s)
    (recovery_constant_pos _ s hr hs) (raw_deletion_increasing_slopes s hs)
    (raw_deletion_decreasing_slopes s hs) x y hx hy heq

theorem raw_positive_lengths_identified (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (t u : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (heq : rawDeletion s (fun i => Real.exp (-t i)) =
      rawDeletion s (fun i => Real.exp (-u i))) : t = u := by
  have htCube (i : ι) : 0 ≤ Real.exp (-t i) ∧ Real.exp (-t i) ≤ 1 := by
    constructor
    · exact (Real.exp_pos _).le
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [ht i])
  have huCube (i : ι) : 0 ≤ Real.exp (-u i) ∧ Real.exp (-u i) ≤ 1 := by
    constructor
    · exact (Real.exp_pos _).le
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hu i])
  have equal := raw_deletion_injective s hs hr _ _ htCube huCube heq
  funext i
  have h := Real.exp_injective (congrFun equal i)
  linarith

theorem raw_residual_certificate (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    (∑ i, |x i - y i|) ≤
      (∑ i, |rawDeletion s x i - rawDeletion s y i|) /
        recoveryConstant (Fintype.card ι) s := by
  apply (le_div_iff₀ (recovery_constant_pos _ s hr hs)).mpr
  simpa only [mul_comm] using raw_deletion_l1_inverse s hs x y hx hy

end CladeLengths
