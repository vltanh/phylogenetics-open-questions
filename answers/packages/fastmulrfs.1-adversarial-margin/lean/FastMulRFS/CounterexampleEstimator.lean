module
public import FastMulRFS.CounterexampleExpectation

@[expose] public section

namespace FastMulRFS.Counterexample
open scoped BigOperators
open Filter Topology

theorem score_category_increment (o : Observation Split) :
    increment (scoreCategory o) = scoreDifference o := by
  have h := score_difference_bounds o
  unfold scoreCategory
  split_ifs with h1 h2
  · simpa [increment] using h1.symm
  · simpa [increment] using h2.symm
  · simp only [increment]
    omega

theorem list_difference_walk {Ω : Type*} (obs : Ω → Observation Split) (xs : List Ω) :
    listScore obs rivalSplits xs - listScore obs trueSplits xs =
      (walk (xs.map (fun x => scoreCategory (obs x))) : ℝ) := by
  induction xs with
  | nil => simp [listScore,walk]
  | cons x xs ih =>
    simp only [listScore,List.map_cons,List.sum_cons,walk,Int.cast_add,
      score_category_increment,scoreDifference,Int.cast_sub,Int.cast_natCast] at *
    linarith

/-- Exact optimization excludes the true tree whenever the rival has entered
the complete-family search space and has a strictly larger empirical score. -/
theorem estimator_excludes_true {Ω : Type*} (obs : Ω → Observation Split)
    (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (obs x)) →
      listScore obs rivalSplits xs ≤ listScore obs (select xs) xs)
    (xs : List Ω) (hw : ∃ x ∈ xs, FullWitness rivalSplits (obs x))
    (hwalk : 0 < walk (xs.map (fun x => scoreCategory (obs x)))) :
    select xs ≠ trueSplits := by
  intro he
  have ho := hopt xs hw
  rw [he] at ho
  have hg := list_difference_walk obs xs
  have hp : (0 : ℝ) < (walk (xs.map (fun x => scoreCategory (obs x))) : ℝ) := by
    exact_mod_cast hwalk
  linarith

variable {Ω : Type*} [Fintype Ω]

theorem score_category_drift (μ : FamilyLaw Ω) (obs : Ω → Observation Split) :
    (∑ x, μ.mass x*(scoreDifference (obs x) : ℝ)) =
      (categoricalRates μ (fun x => scoreCategory (obs x))).p -
      (categoricalRates μ (fun x => scoreCategory (obs x))).q := by
  have h := categorical_sum μ (fun x => scoreCategory (obs x))
    (fun c => (increment c : ℝ))
  simp_rw [score_category_increment] at h
  simpa only [increment,Int.cast_zero,Int.cast_one,
    Int.cast_neg,mul_one,mul_zero,mul_neg,add_zero,sub_eq_add_neg] using h

theorem family_expectation_add (μs : List (FamilyLaw Ω)) (f g : List Ω → ℝ) :
    familyExpectation μs (fun xs => f xs+g xs) =
      familyExpectation μs f+familyExpectation μs g := by
  induction μs generalizing f g with
  | nil => rfl
  | cons μ μs ih =>
    simp only [familyExpectation]
    simp_rw [ih,mul_add]
    exact Finset.sum_add_distrib

theorem event_complement (μ : FamilyLaw Ω) (P : Ω → Prop) :
    eventMass μ (fun x => ¬ P x) = 1-eventMass μ P := by
  classical
  have hp : ∀ x, indicator (¬ P x) = 1-indicator (P x) := by
    intro x
    by_cases h : P x <;> simp [indicator,h]
  unfold eventMass
  simp_rw [hp,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,μ.total]

/-- The finite-sample upper bound is a score-tail term plus the probability
that the complete rival witness has not yet entered the search space. Formal part of `thm:countertransfer`. -/
theorem estimator_true_probability_bound (μ : FamilyLaw Ω)
    (obs : Ω → Observation Split) (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (obs x)) →
      listScore obs rivalSplits xs ≤ listScore obs (select xs) xs)
    (hmean : 0 < ∑ x, μ.mass x*(scoreDifference (obs x) : ℝ)) (m : ℕ) :
    familyExpectation (List.replicate m μ) (fun xs => indicator (select xs = trueSplits)) ≤
      (rationalFactor (categoricalRates μ (fun x => scoreCategory (obs x))).p
        (categoricalRates μ (fun x => scoreCategory (obs x))).q)^m +
      (1-eventMass μ (fun x => FullWitness rivalSplits (obs x)))^m := by
  classical
  let cat := fun x => scoreCategory (obs x)
  let r := categoricalRates μ cat
  let W := fun x => FullWitness rivalSplits (obs x)
  have hv : r.Valid := categoricalRates_valid μ cat
  have hgap : r.q < r.p := by
    rw [score_category_drift] at hmean
    change 0 < r.p-r.q at hmean
    linarith
  have hp : ∀ xs, indicator (select xs = trueSplits) ≤
      indicator (walk (xs.map cat) ≤ 0) + indicator (∀ x ∈ xs, ¬ W x) := by
    intro xs
    by_cases ht : walk (xs.map cat) ≤ 0
    · have hi := indicator_le_one (select xs = trueSplits)
      have hn := indicator_nonneg (∀ x ∈ xs, ¬ W x)
      rw [show indicator (walk (xs.map cat) ≤ 0) = 1 by simp [indicator,ht]]
      linarith
    · by_cases hw : ∃ x ∈ xs, W x
      · have he := estimator_excludes_true obs select hopt xs hw (by change 0 < walk (xs.map cat); omega)
        have hn : ¬ (∀ x ∈ xs, ¬ W x) := by
          intro hall
          obtain ⟨x,hx,hWx⟩ := hw
          exact hall x hx hWx
        simp [indicator,he,ht,hn]
      · have hall : ∀ x ∈ xs, ¬ W x := by
          intro x hx hWx
          exact hw ⟨x,hx,hWx⟩
        simpa only [indicator,ite_eq_right ht,ite_eq_left hall,zero_add] using indicator_le_one (select xs = trueSplits)
  have htail : familyExpectation (List.replicate m μ)
      (fun xs => indicator (walk (xs.map cat) ≤ 0)) = iidFailure r.p r.q m := by
    simpa [iidFailure,tail,r] using
      category_pushforward (List.replicate m μ) cat (fun xs => indicator (walk xs ≤ 0))
  have habsent : familyExpectation (List.replicate m μ)
      (fun xs => indicator (∀ x ∈ xs, ¬ W x)) = (1-eventMass μ W)^m := by
    rw [familyExpectation_all,event_complement]
  calc
    _ ≤ familyExpectation (List.replicate m μ) (fun xs =>
        indicator (walk (xs.map cat) ≤ 0)+indicator (∀ x ∈ xs, ¬ W x)) :=
      familyExpectation_mono _ _ _ hp
    _ = iidFailure r.p r.q m+(1-eventMass μ W)^m := by
      rw [family_expectation_add,htail,habsent]
    _ ≤ (rationalFactor r.p r.q)^m+(1-eventMass μ W)^m :=
      add_le_add (iid_geometric_bound r.p r.q hv hgap m) le_rfl

/-- This is strong inconsistency: the probability of returning the true
species tree tends to zero, independently of tie-breaking. Formal part of `thm:countertransfer`. -/
theorem estimator_iid_inconsistent (μ : FamilyLaw Ω)
    (obs : Ω → Observation Split) (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (obs x)) →
      listScore obs rivalSplits xs ≤ listScore obs (select xs) xs)
    (hmean : 0 < ∑ x, μ.mass x*(scoreDifference (obs x) : ℝ))
    (hw : 0 < eventMass μ (fun x => FullWitness rivalSplits (obs x))) :
    Tendsto (fun m => familyExpectation (List.replicate m μ)
      (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  let cat := fun x => scoreCategory (obs x)
  let r := categoricalRates μ cat
  have hv : r.Valid := categoricalRates_valid μ cat
  have hgap : r.q < r.p := by
    rw [score_category_drift] at hmean
    change 0 < r.p-r.q at hmean
    linarith
  have hb := rational_factor_bounds r.p r.q hv hgap
  have hw1 := eventMass_le_one μ (fun x => FullWitness rivalSplits (obs x))
  have hw0 : 0 ≤ 1-eventMass μ (fun x => FullWitness rivalSplits (obs x)) := by linarith
  have hwlt : 1-eventMass μ (fun x => FullWitness rivalSplits (obs x)) < 1 := by linarith
  apply squeeze_zero
  · intro m
    exact familyExpectation_nonneg _ _ (fun _ => indicator_nonneg _)
  · intro m
    exact estimator_true_probability_bound μ obs select hopt hmean m
  · simpa only [add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hb.1 hb.2).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hw0 hwlt)

/-- Discarding empty families divides the mean score gap by a positive
acceptance probability, because the discarded observations have zero score. Formal part of `thm:nothreshold`. -/
theorem conditioned_score_difference (μ : FamilyLaw Ω)
    (obs : Ω → Observation Split) (accept : Ω → Prop)
    (ha : 0 < eventMass μ accept)
    (hz : ∀ x, ¬ accept x → scoreDifference (obs x) = 0) :
    (∑ x, (conditionedLaw μ accept ha).mass x*(scoreDifference (obs x) : ℝ)) =
      (∑ x, μ.mass x*(scoreDifference (obs x) : ℝ))/eventMass μ accept := by
  classical
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : accept x
  · simp [conditionedLaw,hx,div_mul_eq_mul_div]
  · simp [conditionedLaw,hx,hz x hx]

end FastMulRFS.Counterexample
