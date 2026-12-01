module
public import FastMulRFS.Estimator
public import FastMulRFS.BoundaryHistory

@[expose] public section

namespace FastMulRFS
open scoped BigOperators
open Filter Topology

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]

/-- Formal part of `thm:rates`. -/
theorem bd_noLoss_ratio_bounds (e : BDEdge) (he : e.Valid) :
    0 ≤ bdNoLossRatio e ∧ bdNoLossRatio e < 1 := by
  have hr0 : 0 ≤ e.duplication+e.loss := add_nonneg he.1 he.2.1
  have hE0 : 0 < bdNoEvent e := Real.exp_pos _
  have hE1 : bdNoEvent e ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hr0 he.2.2]
  by_cases hr : e.duplication+e.loss = 0
  · simp [bdNoLossRatio, hr]
  · have hrp : 0 < e.duplication+e.loss := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hfrac0 : 0 ≤ e.duplication/(e.duplication+e.loss) := div_nonneg he.1 hr0
    have hfrac1 : e.duplication/(e.duplication+e.loss) ≤ 1 :=
      (div_le_one hrp).mpr (by linarith [he.2.1])
    constructor
    · exact mul_nonneg hfrac0 (sub_nonneg.mpr hE1)
    · have hmul := mul_le_mul_of_nonneg_right hfrac1 (sub_nonneg.mpr hE1)
      unfold bdNoLossRatio
      linarith

/-- Sum the exact no-loss positive-count masses of a marked Yule process.
The k-th summand corresponds to k+1 endpoint lineages; their independent
continuation probability is z^(k+1). Formal part of `thm:rates`. -/
theorem bd_noLoss_geometric (e : BDEdge) (he : e.Valid)
    (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑' k : ℕ, bdNoEvent e*(bdNoLossRatio e)^k*z^(k+1)) = bdNoLoss e z := by
  have hb := bd_noLoss_ratio_bounds e he
  have hprod0 : 0 ≤ bdNoLossRatio e*z := mul_nonneg hb.1 hz
  have hprod1 : bdNoLossRatio e*z < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hb.1 hz1) hb.2
  have hterm : ∀ k : ℕ, bdNoEvent e*(bdNoLossRatio e)^k*z^(k+1) =
      (bdNoEvent e*z)*(bdNoLossRatio e*z)^k := by
    intro k
    rw [pow_succ, mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hprod0 hprod1]
  rfl

theorem bd_two_count_sum (mass : ℕ → ℝ) (x : ℝ) :
    (∑' k, mass k * (if k = 0 then 1 else if k = 1 then x else 0)) =
      mass 0+mass 1*x := by
  have hsupport : (∑' k, mass k * (if k = 0 then 1 else if k = 1 then x else 0)) =
      ∑ k ∈ ({0,1} : Finset ℕ),
        mass k * (if k = 0 then 1 else if k = 1 then x else 0) := by
    apply tsum_eq_sum
    intro k hk
    have h0 : k ≠ 0 := by intro h; apply hk; simp [h]
    have h1 : k ≠ 1 := by intro h; apply hk; simp [h]
    simp [h0, h1]
  simpa using hsupport

theorem bd_one_count_sum (mass : ℕ → ℝ) (x : ℝ) :
    (∑' k, mass k * (if k = 1 then x else 0)) = mass 1*x := by
  exact (tsum_eq_single 1 (fun k hk => by simp [hk])).trans (by simp)

/-- Derive all four new branch recurrences from the classical endpoint
formulas. Only the explicitly listed single-edge distribution identities
are premises: the global marginal recursion is not assumed. Formal part of `thm:rates`. -/
theorem bd_endpoint_recursion (e : BDEdge) (count lossFree : ℕ → ℝ)
    (c : BDValues) (h0 : count 0 = bdP0 e) (h1 : count 1 = bdP1 e)
    (hf0 : lossFree 0 = 0) (hf1 : lossFree 1 = bdNoEvent e)
    (hpgf : (∑' k, lossFree k*c.noLoss^k) = bdNoLoss e c.noLoss) :
    bdEndpointValues count lossFree c = bdBranchValues e c := by
  cases c
  simp only [bdEndpointValues, bdBranchValues, bd_two_count_sum,
    bd_one_count_sum, h0, h1, hf0, hf1, zero_add, hpgf]

theorem bd_internal_recursion (e : BDEdge) (l r : BDModel) :
    bdValues (.speciation e l r) =
      bdBranchValues e (bdChildren (bdValues l) (bdValues r)) := by
  simp only [bdValues, bdBranchValues, bdChildren]
  congr 1 <;> ring

theorem bd_terminal_recursion (e : BDEdge) :
    bdValues (.terminal e) = ⟨1, bdNoLoss e 1, 1-bdP0 e, bdNoLoss e 1⟩ := by
  rfl

/-- Assemble the local endpoint-count interpretation on the entire finite
species tree. The premises are the classical single-edge identities and
independent branching (the endpoint-count semantics), not the global
closed-form marginal equalities used by the estimator certificate. Formal part of `thm:rates`. -/
theorem bd_recursion_from_endpoints
    (values : BDModel → BDValues) (count lossFree : BDEdge → ℕ → ℝ)
    (h0 : ∀ e, e.Valid → count e 0 = bdP0 e)
    (h1 : ∀ e, e.Valid → count e 1 = bdP1 e)
    (hf0 : ∀ e, e.Valid → lossFree e 0 = 0)
    (hf1 : ∀ e, e.Valid → lossFree e 1 = bdNoEvent e)
    (hpgf : ∀ e, e.Valid → ∀ z, 0 ≤ z → z ≤ 1 →
      (∑' k, lossFree e k*z^k) = bdNoLoss e z)
    (hrange : ∀ t, t.Valid → 0 ≤ (values t).noLoss ∧ (values t).noLoss ≤ 1)
    (hleaf : ∀ e, e.Valid → values (.terminal e) =
      ⟨1, ∑' k, lossFree e k, 1-count e 0, ∑' k, lossFree e k⟩)
    (hbranch : ∀ e l r, e.Valid → l.Valid → r.Valid → values (.speciation e l r) =
      bdEndpointValues (count e) (lossFree e) (bdChildren (values l) (values r)))
    (model : BDModel) (hvalid : model.Valid) : values model = bdValues model := by
  induction model with
  | terminal e =>
    have he : (∑' k, lossFree e k) = bdNoLoss e 1 := by
      simpa using hpgf e hvalid 1 (by norm_num) (by norm_num)
    rw [hleaf e hvalid, he, h0 e hvalid]
    rfl
  | speciation e l r ihl ihr =>
    rcases hvalid with ⟨hve, hvl, hvr⟩
    have hz0 : 0 ≤ (values l).noLoss*(values r).noLoss :=
      mul_nonneg (hrange l hvl).1 (hrange r hvr).1
    have hz1 : (values l).noLoss*(values r).noLoss ≤ 1 := by
      calc
        (values l).noLoss*(values r).noLoss ≤ 1*(values r).noLoss :=
          mul_le_mul_of_nonneg_right (hrange l hvl).2 (hrange r hvr).1
        _ ≤ 1 := by simpa using (hrange r hvr).2
    rw [hbranch e l r hve hvl hvr]
    rw [bd_endpoint_recursion e (count e) (lossFree e)
      (bdChildren (values l) (values r)) (h0 e hve) (h1 e hve) (hf0 e hve) (hf1 e hve)
      (hpgf e hve _ hz0 hz1)]
    rw [ihl hvl, ihr hvr]
    exact (bd_internal_recursion e l r).symm

theorem familyExpectation_mul_left (μs : List (FamilyLaw Ω))
    (c : ℝ) (f : List Ω → ℝ) :
    familyExpectation μs (fun xs => c*f xs) = c*familyExpectation μs f := by
  induction μs generalizing f with
  | nil => rfl
  | cons μ μs ih =>
    simp only [familyExpectation]
    simp_rw [ih]
    calc
      (∑ x, μ.mass x*(c*familyExpectation μs (fun xs => f (x::xs)))) =
          ∑ x, c*(μ.mass x*familyExpectation μs (fun xs => f (x::xs))) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = c*(∑ x, μ.mass x*familyExpectation μs (fun xs => f (x::xs))) :=
        (Finset.mul_sum _ _ _).symm

/-- Independent continuations of k lineages multiply their event
probabilities. This is the exponent used in the no-loss PGF, derived from
the same finite-law product semantics as the estimator bound. Formal part of `thm:rates`. -/
theorem familyExpectation_all (μ : FamilyLaw Ω) (P : Ω → Prop) (k : ℕ) :
    familyExpectation (List.replicate k μ)
      (fun xs => indicator (∀ x ∈ xs, P x)) = (eventMass μ P)^k := by
  classical
  have hi : ∀ x xs, indicator (∀ y ∈ x :: xs, P y) =
      indicator (P x)*indicator (∀ y ∈ xs, P y) := by
    intro x xs
    by_cases hx : P x <;> by_cases hs : ∀ y ∈ xs, P y <;>
      simp [indicator, List.forall_mem_cons, hx, hs]
  induction k with
  | zero => simp [familyExpectation, indicator]
  | succ k ih =>
    simp only [List.replicate_succ, familyExpectation]
    simp_rw [hi]
    simp_rw [familyExpectation_mul_left]
    rw [ih]
    simp only [← mul_assoc, ← Finset.sum_mul, eventMass, pow_succ] <;> ring


theorem eventMass_nonneg (μ : FamilyLaw Ω) (P : Ω → Prop) :
    0 ≤ eventMass μ P := by
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (indicator_nonneg _))

theorem eventMass_mono (μ : FamilyLaw Ω) (P Q : Ω → Prop)
    (hPQ : ∀ x, P x → Q x) : eventMass μ P ≤ eventMass μ Q := by
  classical
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  by_cases hp : P x
  · simp [indicator, hp, hPQ x hp]
  · have hz : indicator (P x) = 0 := by simp [indicator, hp]
    rw [hz]
    exact indicator_nonneg _

theorem eventMass_le_one (μ : FamilyLaw Ω) (P : Ω → Prop) :
    eventMass μ P ≤ 1 := by
  calc
    eventMass μ P ≤ ∑ x, μ.mass x * 1 :=
      Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (indicator_le_one _) (μ.nonneg x))
    _ = 1 := by simpa using μ.total

/-- Exact inclusion-exclusion on the finite joint law of observations and
latent history-event flags. No independence between flags is assumed. -/
theorem eventMass_neither (μ : FamilyLaw Ω) (K F : Ω → Prop) :
    eventMass μ (fun x => ¬ (K x ∨ F x)) =
      1-eventMass μ K-eventMass μ F+eventMass μ (fun x => K x ∧ F x) := by
  classical
  have hp : ∀ x, indicator (¬ (K x ∨ F x)) =
      1-indicator (K x)-indicator (F x)+indicator (K x ∧ F x) := by
    intro x
    by_cases hk : K x <;> by_cases hf : F x <;> simp [indicator, hk, hf]
  unfold eventMass
  simp_rw [hp]
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, μ.total]

theorem categorical_full_mass (μ : FamilyLaw Ω) (obs : Ω → Observation β)
    (A : Finset β) :
    (categoricalRates μ (fun x => category A (obs x))).p =
      eventMass μ (fun x => FullWitness A (obs x)) := by
  classical
  unfold categoricalRates eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hw : FullWitness A (obs x)
  · simp [category, indicator, hw]
  · by_cases hc : Compatible A (obs x) <;> simp [category, indicator, hw, hc]

theorem categorical_bad_mass (μ : FamilyLaw Ω) (obs : Ω → Observation β)
    (A : Finset β) :
    (categoricalRates μ (fun x => category A (obs x))).q =
      eventMass μ (fun x => ¬ Compatible A (obs x)) := by
  classical
  unfold categoricalRates eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hw : FullWitness A (obs x)
  · have hc := full_witness_compatible A (obs x) hw
    simp [category, indicator, hw, hc]
  · by_cases hc : Compatible A (obs x) <;> simp [category, indicator, hw, hc]

/-- The four exact history-event probabilities give a lower witness bound
and an upper adversarial bound. In the birth-death application K is the
boundary-capped event, F is no loss, and W is the complete capped event.
The history-to-compression proof is `boundary_compression_erasure`; the
loss-only and duplication-only compatibility facts are source background. Formal part of `thm:rates`. -/
theorem bd_event_probability_bounds (μ : FamilyLaw Ω)
    (obs : Ω → Observation β) (A : Finset β) (K F W : Ω → Prop)
    (hK : ∀ x, K x → Compatible A (obs x))
    (hF : ∀ x, F x → Compatible A (obs x))
    (hW : ∀ x, W x → FullWitness A (obs x)) (v : BDValues)
    (hU : eventMass μ K = v.capped) (hV : eventMass μ F = v.noLoss)
    (hJ : eventMass μ W = v.witness)
    (hI : eventMass μ (fun x => K x ∧ F x) = v.overlap) :
    v.witness ≤ (categoricalRates μ (fun x => category A (obs x))).p ∧
      (categoricalRates μ (fun x => category A (obs x))).q ≤ bdAdverseBound v := by
  constructor
  · rw [categorical_full_mass, ← hJ]
    exact eventMass_mono μ W _ hW
  · rw [categorical_bad_mass]
    have hb := eventMass_mono μ (fun x => ¬ Compatible A (obs x))
      (fun x => ¬ (K x ∨ F x)) (by
        intro x hn h
        rcases h with hk | hf
        · exact hn (hK x hk)
        · exact hn (hF x hf))
    rw [eventMass_neither μ K F, hU, hV, hI] at hb
    exact hb

/-- Witness and potentially adverse events are disjoint, so the two
computable bounding masses themselves form a valid categorical law. Formal part of `thm:rates`. -/
theorem bd_event_bounds_valid (μ : FamilyLaw Ω) (K F W : Ω → Prop)
    (hWK : ∀ x, W x → K x) (v : BDValues)
    (hU : eventMass μ K = v.capped) (hV : eventMass μ F = v.noLoss)
    (hJ : eventMass μ W = v.witness)
    (hI : eventMass μ (fun x => K x ∧ F x) = v.overlap) :
    (Rates.mk v.witness (bdAdverseBound v)).Valid := by
  classical
  have hQ : eventMass μ (fun x => ¬ (K x ∨ F x)) = bdAdverseBound v := by
    rw [eventMass_neither μ K F, hU, hV, hI]
    rfl
  refine ⟨hJ ▸ eventMass_nonneg μ W, hQ ▸ eventMass_nonneg μ _, ?_⟩
  rw [← hJ, ← hQ]
  unfold eventMass
  rw [← Finset.sum_add_distrib, ← μ.total]
  apply Finset.sum_le_sum
  intro x _
  by_cases hw : W x
  · simp [indicator, hw, hWK x hw]
  · by_cases hk : K x <;> by_cases hf : F x <;>
      simp [indicator, hw, hk, hf, μ.nonneg x]

theorem factor_le_from_probability_bounds (p q J Q z : ℝ)
    (hp : J ≤ p) (hq : q ≤ Q) (hz : 0 < z) (hz1 : z ≤ 1) :
    factor ⟨p,q⟩ z ≤ factor ⟨J,Q⟩ z := by
  have hgood := mul_le_mul_of_nonpos_right hp (sub_nonpos.mpr hz1)
  have hinv : 1 ≤ 1/z := (le_div_iff₀ hz).mpr (by simpa using hz1)
  have hbad := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hinv)
  have hleft : factor ⟨p,q⟩ z = 1+p*(z-1)+q*(1/z-1) := by
    unfold factor
    ring
  have hright : factor ⟨J,Q⟩ z = 1+J*(z-1)+Q*(1/z-1) := by
    unfold factor
    ring
  rw [hleft, hright]
  linarith

/-- A directly computable rate bound for the actual estimator, not merely
for an auxiliary walk. This holds at every exponential tilt. Formal part of `thm:rates`. -/
theorem estimator_parameter_tilt {Ω : Type*} [Fintype Ω]
    (obs : Ω → Observation β) (A : Finset β) (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (μ : FamilyLaw Ω) (J Q z : ℝ)
    (hp : J ≤ (categoricalRates μ (fun x => category A (obs x))).p)
    (hq : (categoricalRates μ (fun x => category A (obs x))).q ≤ Q)
    (hz : 0 < z) (hz1 : z ≤ 1) (m : ℕ) :
    familyExpectation (List.replicate m μ) (fun xs => indicator (select xs ≠ A)) ≤
      (factor ⟨J,Q⟩ z)^m := by
  let r := categoricalRates μ (fun x => category A (obs x))
  have hv : r.Valid := categoricalRates_valid μ _
  have hn : 0 ≤ factor r z := by
    unfold factor
    exact add_nonneg (add_nonneg (by linarith [hv.2.2])
      (mul_nonneg hv.1 hz.le)) (div_nonneg hv.2.1 hz.le)
  have hb := estimator_error_bound obs A select hcard hopt (List.replicate m μ) z hz hz1
  have hpower : familyExpectation (List.replicate m μ)
      (fun xs => indicator (select xs ≠ A)) ≤ (factor r z)^m := by
    simpa [moment, r] using hb
  exact le_trans hpower (pow_le_pow_left₀ hn
    (factor_le_from_probability_bounds r.p r.q J Q z hp hq hz hz1) m)

/-- The parameter certificate closes the p>q hypothesis of the previous
estimator theorem. Marginal identities are the classical branching-model
interpretation of the explicit `bdValues` recursion, stated transparently
rather than replaced by a custom axiom about the desired conclusion. Formal part of `thm:rates`. -/
theorem birth_death_rate_consistency (obs : Ω → Observation β) (A : Finset β)
    (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (μ : FamilyLaw Ω) (model : BDModel) (_hvalid : model.Valid) (K F W : Ω → Prop)
    (hK : ∀ x, K x → Compatible A (obs x))
    (hF : ∀ x, F x → Compatible A (obs x))
    (hW : ∀ x, W x → FullWitness A (obs x))
    (hU : eventMass μ K = (bdValues model).capped)
    (hV : eventMass μ F = (bdValues model).noLoss)
    (hJ : eventMass μ W = (bdValues model).witness)
    (hI : eventMass μ (fun x => K x ∧ F x) = (bdValues model).overlap)
    (hmargin : 0 < bdMargin (bdValues model)) :
    Tendsto (fun m => familyExpectation (List.replicate m μ)
      (fun xs => indicator (select xs ≠ A))) atTop (𝓝 0) := by
  have hb := bd_event_probability_bounds μ obs A K F W hK hF hW
    (bdValues model) hU hV hJ hI
  apply estimator_iid_consistent obs A select hcard hopt μ
  unfold bdMargin at hmargin
  linarith [hb.1, hb.2]

/-- Conditioning divides accepted event masses by the acceptance probability.
This exact identity handles extinction and taxon-coverage ascertainment. Formal part of `thm:ascertainment`. -/
theorem conditioned_event_mass (μ : FamilyLaw Ω) (accept P : Ω → Prop)
    (ha : 0 < eventMass μ accept) :
    eventMass (conditionedLaw μ accept ha) P =
      eventMass μ (fun x => accept x ∧ P x)/eventMass μ accept := by
  classical
  unfold eventMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : accept x <;> by_cases hp : P x <;>
    simp [conditionedLaw, indicator, hx, hp, eventMass]

theorem conditioned_event_le (μ : FamilyLaw Ω) (accept P : Ω → Prop)
    (ha : 0 < eventMass μ accept) :
    eventMass (conditionedLaw μ accept ha) P ≤
      eventMass μ P/eventMass μ accept := by
  rw [conditioned_event_mass]
  exact div_le_div_of_nonneg_right
    (eventMass_mono μ _ P (fun _ h => h.2)) ha.le

theorem conditioned_accepted_event (μ : FamilyLaw Ω) (accept W : Ω → Prop)
    (ha : 0 < eventMass μ accept) (hW : ∀ x, W x → accept x) :
    eventMass (conditionedLaw μ accept ha) W =
      eventMass μ W/eventMass μ accept := by
  rw [conditioned_event_mass]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have hh : (accept x ∧ W x) ↔ W x := ⟨And.right, fun hw => ⟨hW x hw, hw⟩⟩
  simp [eventMass, hh]

/-- Every witness survives the filter. Potentially adverse rejected families
can only decrease the numerator of the bad probability. Formal part of `thm:ascertainment`. -/
theorem conditioned_probability_bounds (μ : FamilyLaw Ω)
    (obs : Ω → Observation β) (A : Finset β) (accept W : Ω → Prop)
    (ha : 0 < eventMass μ accept)
    (hWA : ∀ x, W x → accept x)
    (hWF : ∀ x, W x → FullWitness A (obs x)) (Q : ℝ)
    (hQ : eventMass μ (fun x => ¬ Compatible A (obs x)) ≤ Q) :
    eventMass μ W/eventMass μ accept ≤
        (categoricalRates (conditionedLaw μ accept ha)
          (fun x => category A (obs x))).p ∧
      (categoricalRates (conditionedLaw μ accept ha)
          (fun x => category A (obs x))).q ≤ Q/eventMass μ accept := by
  constructor
  · rw [categorical_full_mass, ← conditioned_accepted_event μ accept W ha hWA]
    exact eventMass_mono _ _ _ hWF
  · rw [categorical_bad_mass]
    exact le_trans (conditioned_event_le μ accept _ ha)
      (div_le_div_of_nonneg_right hQ ha.le)

/-- A positive rate margin remains positive after usual family ascertainment.
In particular, discarding extinct or incomplete families preserves the
consistency certificate because complete capped witnesses are accepted. Formal part of `thm:ascertainment`. -/
theorem conditioned_parameter_consistency (obs : Ω → Observation β)
    (A : Finset β) (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (μ : FamilyLaw Ω) (accept W : Ω → Prop)
    (ha : 0 < eventMass μ accept)
    (hWA : ∀ x, W x → accept x)
    (hWF : ∀ x, W x → FullWitness A (obs x)) (Q : ℝ)
    (hQ : eventMass μ (fun x => ¬ Compatible A (obs x)) ≤ Q)
    (hmargin : Q < eventMass μ W) :
    Tendsto (fun m => familyExpectation (List.replicate m (conditionedLaw μ accept ha))
      (fun xs => indicator (select xs ≠ A))) atTop (𝓝 0) := by
  have hb := conditioned_probability_bounds μ obs A accept W ha hWA hWF Q hQ
  have hd := (div_lt_div_iff_of_pos_right ha).mpr hmargin
  apply estimator_iid_consistent obs A select hcard hopt (conditionedLaw μ accept ha)
  exact lt_of_le_of_lt hb.2 (lt_of_lt_of_le hd hb.1)

end FastMulRFS
