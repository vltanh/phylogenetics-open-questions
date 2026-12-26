module
public import FastMulRFS.Probability

@[expose] public section

namespace FastMulRFS
open scoped BigOperators
open Filter Topology
variable {β : Type*} [DecidableEq β]

/-- Classification is a function of the observed family, not an independent label. -/
theorem increment_category (A : Finset β) (o : Observation β) :
    (increment (category A o) : ℝ) =
      indicator (FullWitness A o) - indicator (¬ Compatible A o) := by
  classical
  by_cases hw : FullWitness A o
  · have hc := full_witness_compatible A o hw
    simp [category,indicator,hw,hc,increment]
  · by_cases hc : Compatible A o <;> simp [category,indicator,hw,hc,increment]

theorem full_list_margin {Ω : Type*} (obs : Ω → Observation β)
    (A B : Finset β) (hcard : A.card = B.card) (xs : List Ω) :
    ((A \ B).card : ℝ) * (walk (xs.map (fun x => category A (obs x))) : ℝ) ≤
    listScore obs A xs - listScore obs B xs := by
  induction xs with
  | nil => simp [listScore,walk]
  | cons x xs ih =>
    have h := full_pointwise A B hcard (obs x)
    rw [← increment_category A (obs x)] at h
    simp only [List.map_cons,walk,Int.cast_add,listScore,List.sum_cons] at *
    nlinarith

theorem positive_walk_has_good (xs : List Outcome) (h : 0 < walk xs) :
    Outcome.good ∈ xs := by
  induction xs with
  | nil => simp [walk] at h
  | cons x xs ih =>
    cases x with
    | good => simp
    | neutral =>
      have hp : 0 < walk xs := by simpa [walk,increment] using h
      exact List.mem_cons_of_mem _ (ih hp)
    | bad =>
      have hp : 0 < walk xs := by simp only [walk,increment] at h; omega
      exact List.mem_cons_of_mem _ (ih hp)

/-- Exact RF optimization and the complete-family search-space guarantee force
correct output whenever the empirical category walk is positive. Formal part of `thm:full`. -/
theorem estimator_correct {Ω : Type*} (obs : Ω → Observation β)
    (A : Finset β) (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (xs : List Ω) (hwalk : 0 < walk (xs.map (fun x => category A (obs x)))) :
    select xs = A := by
  classical
  have hgood := positive_walk_has_good _ hwalk
  obtain ⟨x,hx,hcat⟩ := List.mem_map.mp hgood
  have hw : FullWitness A (obs x) := by
    by_contra hn
    by_cases hc : Compatible A (obs x) <;> simp [category,hn,hc] at hcat
  have ho := hopt xs ⟨x,hx,hw⟩
  by_contra hne
  have hd : (0 : ℝ) < (A \ select xs).card := by
    exact_mod_cast sdiff_pos_of_ne A (select xs) (hcard xs).symm (Ne.symm hne)
  have hp : (0 : ℝ) < (walk (xs.map (fun x => category A (obs x))) : ℝ) := by
    exact_mod_cast hwalk
  have hg := full_list_margin obs A (select xs) (hcard xs).symm xs
  have hm := mul_pos hd hp
  linarith

theorem familyExpectation_nonneg {Ω : Type*} [Fintype Ω]
    (μs : List (FamilyLaw Ω)) (f : List Ω → ℝ) (hf : ∀ xs, 0 ≤ f xs) :
    0 ≤ familyExpectation μs f := by
  induction μs generalizing f with
  | nil => exact hf []
  | cons μ μs ih =>
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (ih _ (fun xs => hf _)))

theorem familyExpectation_mono {Ω : Type*} [Fintype Ω]
    (μs : List (FamilyLaw Ω)) (f g : List Ω → ℝ) (hfg : ∀ xs, f xs ≤ g xs) :
    familyExpectation μs f ≤ familyExpectation μs g := by
  induction μs generalizing f g with
  | nil => exact hfg []
  | cons μ μs ih =>
    exact Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (ih _ _ (fun xs => hfg _)) (μ.nonneg x))

/-- The three category masses are derived by summing the actual observation law. -/
theorem categoricalRates_valid {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (cat : Ω → Outcome) : (categoricalRates μ cat).Valid := by
  classical
  have hp : 0 ≤ ∑ x, if cat x = .good then μ.mass x else 0 := by
    exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [μ.nonneg x])
  have hq : 0 ≤ ∑ x, if cat x = .bad then μ.mass x else 0 := by
    exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [μ.nonneg x])
  refine ⟨hp,hq,?_⟩
  change (∑ x, if cat x = .good then μ.mass x else 0) +
    (∑ x, if cat x = .bad then μ.mass x else 0) ≤ 1
  rw [← Finset.sum_add_distrib,← μ.total]
  apply Finset.sum_le_sum
  intro x _
  cases h : cat x <;> simp [h,μ.nonneg x]

theorem categorical_sum {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (cat : Ω → Outcome) (f : Outcome → ℝ) :
    (∑ x, μ.mass x * f (cat x)) =
      (categoricalRates μ cat).p * f .good +
      (1-(categoricalRates μ cat).p-(categoricalRates μ cat).q) * f .neutral +
      (categoricalRates μ cat).q * f .bad := by
  classical
  have hpoint : ∀ x, μ.mass x * f (cat x) =
    (if cat x = .good then μ.mass x else 0) * f .good +
    (μ.mass x - (if cat x = .good then μ.mass x else 0) -
      (if cat x = .bad then μ.mass x else 0)) * f .neutral +
    (if cat x = .bad then μ.mass x else 0) * f .bad := by
    intro x
    cases h : cat x <;> simp [h]
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib,sub_mul,Finset.sum_sub_distrib,← Finset.sum_mul,μ.total,categoricalRates]

/-- Exact pushforward of independent family laws to their derived categories.
No independence is postulated between category and family. Formal part of `thm:product`. -/
theorem category_pushforward {Ω : Type*} [Fintype Ω]
    (μs : List (FamilyLaw Ω)) (cat : Ω → Outcome) (f : List Outcome → ℝ) :
    familyExpectation μs (fun xs => f (xs.map cat)) =
      expectation (μs.map (fun μ => categoricalRates μ cat)) f := by
  induction μs generalizing f with
  | nil => rfl
  | cons μ μs ih =>
    simp only [familyExpectation,List.map_cons,expectation]
    have hrec (c : Outcome) :
        familyExpectation μs (fun xs => f (c :: xs.map cat)) =
          expectation (μs.map (fun ν => categoricalRates ν cat)) (fun xs => f (c::xs)) :=
      ih (fun xs => f (c::xs))
    simp_rw [hrec]
    exact categorical_sum μ cat (fun c =>
      expectation (μs.map (fun ν => categoricalRates ν cat)) (fun xs => f (c::xs)))

/-- A full estimator-level bound under independent, nonidentical actual family laws. Formal part of `thm:product`. -/
theorem estimator_error_bound {Ω : Type*} [Fintype Ω]
    (obs : Ω → Observation β) (A : Finset β) (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (μs : List (FamilyLaw Ω)) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    familyExpectation μs (fun xs => indicator (select xs ≠ A)) ≤
      moment (μs.map (fun μ => categoricalRates μ (fun x => category A (obs x)))) z := by
  classical
  let cat := fun x => category A (obs x)
  have hpoint : ∀ xs, indicator (select xs ≠ A) ≤ indicator (walk (xs.map cat) ≤ 0) := by
    intro xs
    by_cases hs : walk (xs.map cat) ≤ 0
    · simpa [indicator,hs] using indicator_le_one (select xs ≠ A)
    · have he := estimator_correct obs A select hcard hopt xs (by change 0 < walk (xs.map cat); omega)
      simp [indicator,hs,he]
  calc
    familyExpectation μs (fun xs => indicator (select xs ≠ A)) ≤
        familyExpectation μs (fun xs => indicator (walk (xs.map cat) ≤ 0)) :=
      familyExpectation_mono μs _ _ hpoint
    _ = tail (μs.map (fun μ => categoricalRates μ cat)) 0 := by
      simpa [tail] using category_pushforward μs cat (fun xs => indicator (walk xs ≤ 0))
    _ ≤ moment (μs.map (fun μ => categoricalRates μ cat)) z := by
      apply le_trans (tail_le_moment _ _ z hz hz1 0) (by simp)
      intro r hr
      obtain ⟨μ,_,rfl⟩ := List.mem_map.mp hr
      exact categoricalRates_valid μ cat

/-- Actual estimator consistency for iid family observations, with p and q
computed from those observations. The search/optimization assumption is exactly
the published FastMulRFS guarantee when a complete true family is observed. Formal part of `thm:iid`. -/
theorem estimator_iid_consistent {Ω : Type*} [Fintype Ω]
    (obs : Ω → Observation β) (A : Finset β) (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (μ : FamilyLaw Ω)
    (hgap : (categoricalRates μ (fun x => category A (obs x))).q <
      (categoricalRates μ (fun x => category A (obs x))).p) :
    Tendsto (fun m => familyExpectation (List.replicate m μ)
      (fun xs => indicator (select xs ≠ A))) atTop (𝓝 0) := by
  let r := categoricalRates μ (fun x => category A (obs x))
  have hv : r.Valid := categoricalRates_valid μ _
  have hz := rational_tilt_bounds r.p r.q hv.2.1 hgap
  have hc := rational_factor_bounds r.p r.q hv hgap
  apply squeeze_zero (g := fun m => rationalFactor r.p r.q ^ m)
  · intro m; exact familyExpectation_nonneg _ _ (fun _ => indicator_nonneg _)
  · intro m
    have hb := estimator_error_bound obs A select hcard hopt (List.replicate m μ)
      (rationalTilt r.p r.q) hz.1 hz.2
    have hmap : (List.replicate m μ).map
        (fun ν => categoricalRates ν (fun x => category A (obs x))) = List.replicate m r := by
      simp [r]
    rw [hmap] at hb
    have he : factor r (rationalTilt r.p r.q) = rationalFactor r.p r.q :=
      rational_factor_identity r.p r.q hv.2.1 hgap
    simpa [moment,he] using hb
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one hc.1 hc.2

end FastMulRFS
