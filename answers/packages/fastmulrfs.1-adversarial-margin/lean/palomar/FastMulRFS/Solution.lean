module
public import FastMulRFS.Main

@[expose] public section

/-! Exact matching target statements, discharged by the source-reviewed proof modules. -/

open scoped BigOperators
open Filter Topology
open FastMulRFS
open FastMulRFS.Counterexample

namespace FastMulRFSChallenge

attribute [local instance] Classical.propDecidable
variable {α γ Ω : Type*} [DecidableEq α] [DecidableEq γ] [Fintype Ω]
variable {β : Type*} [DecidableEq β]

/-- Lemma 1: restriction does not increase split differences. -/
theorem image_sdiff_card_le (A B : Finset β) (f : β → β) :
    (A.image f \ B.image f).card ≤ (A \ B).card := by
  exact FastMulRFS.image_sdiff_card_le A B f

/-- Lemma 1: arbitrary-family score influence. -/
theorem score_gain_le (A B : Finset β) (o : Observation β) :
    score B o ≤ score A o + (B \ A).card := by
  exact FastMulRFS.score_gain_le A B o

/-- Theorem 2: weighted full-family margin. -/
theorem full_profile_margin {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ((A \ B).card : ℝ) * (fullMass I w o A - badMass I w o A) ≤
    profileScore I w o A - profileScore I w o B := by
  exact FastMulRFS.full_profile_margin I w o A B hcard hw

/-- Theorem 2: uniqueness under positive full-witness surplus. -/
theorem full_profile_unique {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hneq : A ≠ B)
    (hm : badMass I w o A < fullMass I w o A) :
    profileScore I w o B < profileScore I w o A := by
  exact FastMulRFS.full_profile_unique I w o A B hcard hw hneq hm

/-- Theorem 3: splitwise margin. -/
theorem split_profile_margin {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ s ∈ A \ B, splitMass I w o A s) -
      (A \ B).card * badMass I w o A ≤
    profileScore I w o A - profileScore I w o B := by
  exact FastMulRFS.split_profile_margin I w o A B hcard hw

/-- Theorem 3: splitwise uniqueness. -/
theorem split_profile_unique {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A B : Finset β) (hcard : A.card = B.card)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hneq : A ≠ B)
    (hcover : ∀ s ∈ A, badMass I w o A < splitMass I w o A s) :
    profileScore I w o B < profileScore I w o A := by
  exact FastMulRFS.split_profile_unique I w o A B hcard hw hneq hcover

/-- Theorem 3: true splits enter the constrained search space. -/
theorem truth_in_search_space {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A «Σ» : Finset β)
    (hw : ∀ i ∈ I, 0 ≤ w i) («hΣ» : ContainsComplete I o «Σ»)
    (hcover : ∀ s ∈ A, badMass I w o A < splitMass I w o A s) : A ⊆ «Σ» := by
  exact FastMulRFS.truth_in_search_space I w o A «Σ» hw «hΣ» hcover

/-- Theorem 3: splitwise criterion strengthens full witnesses. -/
theorem fullMass_le_splitMass {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (o : ι → Observation β) (A : Finset β) (s : β) (hs : s ∈ A)
    (hw : ∀ i ∈ I, 0 ≤ w i) : fullMass I w o A ≤ splitMass I w o A s := by
  exact FastMulRFS.fullMass_le_splitMass I w o A s hs hw

/-- Theorem 2: actual selector returns the truth. -/
theorem estimator_correct {Ω : Type*} (obs : Ω → Observation β)
    (A : Finset β) (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (xs : List Ω) (hwalk : 0 < walk (xs.map (fun x => category A (obs x)))) :
    select xs = A := by
  exact FastMulRFS.estimator_correct obs A select hcard hopt xs hwalk

/-- Theorem 4: exact finite categorical product bound. -/
theorem tail_le_moment (rs : List Rates) (hv : ∀ r ∈ rs, r.Valid)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (a : ℤ) :
    tail rs a ≤ z^a * moment rs z := by
  exact FastMulRFS.tail_le_moment rs hv z hz hz1 a

/-- Theorem 4: actual family-law pushforward. -/
theorem category_pushforward {Ω : Type*} [Fintype Ω]
    (μs : List (FamilyLaw Ω)) (cat : Ω → Outcome) (f : List Outcome → ℝ) :
    familyExpectation μs (fun xs => f (xs.map cat)) =
      expectation (μs.map (fun μ => categoricalRates μ cat)) f := by
  exact FastMulRFS.category_pushforward μs cat f

/-- Theorem 4: estimator error under independent nonidentical families. -/
theorem estimator_error_bound {Ω : Type*} [Fintype Ω]
    (obs : Ω → Observation β) (A : Finset β) (select : List Ω → Finset β)
    (hcard : ∀ xs, (select xs).card = A.card)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness A (obs x)) →
      listScore obs A xs ≤ listScore obs (select xs) xs)
    (μs : List (FamilyLaw Ω)) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    familyExpectation μs (fun xs => indicator (select xs ≠ A)) ≤
      moment (μs.map (fun μ => categoricalRates μ (fun x => category A (obs x)))) z := by
  exact FastMulRFS.estimator_error_bound obs A select hcard hopt μs z hz hz1

/-- Theorem 4: exact no-adversary certificate-failure product. -/
theorem tail_zeroq (rs : List Rates) (hq : ∀ r ∈ rs, r.q = 0) :
    tail rs 0 = (rs.map (fun r => 1-r.p)).prod := by
  exact FastMulRFS.tail_zeroq rs hq

/-- Theorem 5: optimal exponential factor. -/
theorem optimal_factor (u v z : ℝ) (hz : 0 < z) :
    1-(u-v)^2 ≤ factor ⟨u^2,v^2⟩ z := by
  exact FastMulRFS.optimal_factor u v z hz

/-- Theorem 5: optimized IID categorical bound. -/
theorem iid_optimal_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hvu : v < u) (hs : u^2+v^2 ≤ 1) (m : ℕ) :
    iidFailure (u^2) (v^2) m ≤ (1-(u-v)^2)^m := by
  exact FastMulRFS.iid_optimal_bound u v hu hv hvu hs m

/-- Theorem 5: square-root-free geometric bound. -/
theorem iid_geometric_bound (p q : ℝ) (hv : (Rates.mk p q).Valid)
    (hqp : q < p) (m : ℕ) : iidFailure p q m ≤ (rationalFactor p q)^m := by
  exact FastMulRFS.iid_geometric_bound p q hv hqp m

/-- Theorem 5: actual IID estimator consistency. -/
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
  exact FastMulRFS.estimator_iid_consistent obs A select hcard hopt μ hgap

/-- Proposition 6: first literal species quartet. -/
theorem species0_splits : GeneTree.splits species0 =
    {({{0,1},{2,3}} : Finset (Finset (Fin 4)))} := by
  exact FastMulRFS.species0_splits

/-- Proposition 6: second literal species quartet. -/
theorem species1_splits : GeneTree.splits species1 =
    {({{0,2},{1,3}} : Finset (Finset (Fin 4)))} := by
  exact FastMulRFS.species1_splits

/-- Proposition 6 and Theorem 7: duplication-only star. -/
theorem hidden0_splits : GeneTree.splits hidden0 = ∅ := by
  exact FastMulRFS.hidden0_splits

/-- Theorem 7: duplication-only star in the other world. -/
theorem hidden1_splits : GeneTree.splits hidden1 = ∅ := by
  exact FastMulRFS.hidden1_splits

/-- Proposition 6: explicit copy losses realize the alternative quartet. -/
theorem complementary_losses_realize_alternative :
    (GeneTree.prune retainComplementary taggedDuplication).map
      (GeneTree.map Prod.fst) = some species1 := by
  exact FastMulRFS.complementary_losses_realize_alternative

/-- Proposition 6: copy tags describe the duplicated source genealogy. -/
theorem tagged_duplication_erases :
    GeneTree.map Prod.fst taggedDuplication = hidden0 := by
  exact FastMulRFS.tagged_duplication_erases

/-- Proposition 6: exact p-q score margin and sharpness. -/
theorem quartet_mixture_gap (p q : ℝ) :
    p * (score (GeneTree.splits species0) ⟨id,GeneTree.splits species0⟩ : ℝ) +
      q * score (GeneTree.splits species0) ⟨id,GeneTree.splits species1⟩ +
      (1-p-q) * score (GeneTree.splits species0) ⟨id,GeneTree.splits hidden0⟩ -
    (p * score (GeneTree.splits species1) ⟨id,GeneTree.splits species0⟩ +
      q * score (GeneTree.splits species1) ⟨id,GeneTree.splits species1⟩ +
      (1-p-q) * score (GeneTree.splits species1) ⟨id,GeneTree.splits hidden0⟩) = p-q := by
  exact FastMulRFS.quartet_mixture_gap p q

/-- Theorem 7: every gene has positive no-event probability. -/
theorem cleanProbability_bounds (i : ℕ) :
    0 < cleanProbability i ∧ cleanProbability i < 1 := by
  exact FastMulRFS.cleanProbability_bounds i

/-- Theorem 7: telescoping common-star probability. -/
theorem noWitness_exact (m : ℕ) :
    noWitnessProbability m = ((m : ℝ)+2) / (2*((m : ℝ)+1)) := by
  exact FastMulRFS.noWitness_exact m

/-- Theorem 7: persistent common-star probability. -/
theorem noWitness_half (m : ℕ) : (1/2 : ℝ) ≤ noWitnessProbability m := by
  exact FastMulRFS.noWitness_half m

/-- Theorem 7: actual normalized product law has the stated common atom. -/
theorem worldLaw_star_mass (j : Fin 2) (m : ℕ) :
    (worldLaw j m).mass (fun _ => 2) = noWitnessProbability m := by
  exact FastMulRFS.worldLaw_star_mass j m

/-- Theorem 7: common input forces error for randomized decisions. -/
theorem common_atom_error_bound {Ω : Type*} [Fintype Ω]
    (μ0 μ1 : FamilyLaw Ω) (x : Ω) (a : ℝ) (ha : 0 ≤ a)
    (hm0 : a ≤ μ0.mass x) (hm1 : a ≤ μ1.mass x)
    (success0 success1 : Ω → ℝ)
    (hb0 : ∀ y, 0 ≤ success0 y ∧ success0 y ≤ 1)
    (hb1 : ∀ y, 0 ≤ success1 y ∧ success1 y ≤ 1)
    (hs : success0 x + success1 x ≤ 1) :
    a ≤ commonRisk μ0 success0 + commonRisk μ1 success1 := by
  exact FastMulRFS.common_atom_error_bound μ0 μ1 x a ha hm0 hm1 success0 success1 hb0 hb1 hs

/-- Theorem 7: actual two-world selector risks. -/
theorem selector_error_sum (m : ℕ)
    (success : (Fin m → Fin 3) → Fin 2 → ℝ)
    (hb : ∀ xs j, 0 ≤ success xs j ∧ success xs j ≤ 1)
    (hs : ∀ xs, success xs 0 + success xs 1 ≤ 1) :
    noWitnessProbability m ≤
      commonRisk (worldLaw 0 m) (fun xs => success xs 0) +
      commonRisk (worldLaw 1 m) (fun xs => success xs 1) := by
  exact FastMulRFS.selector_error_sum m success hb hs

/-- Theorem 7: no selector is consistent in both nonidentical worlds. -/
theorem nonidentical_selector_obstruction
    (success : (m : ℕ) → (Fin m → Fin 3) → Fin 2 → ℝ)
    (hb : ∀ m xs j, 0 ≤ success m xs j ∧ success m xs j ≤ 1)
    (hs : ∀ m xs, success m xs 0 + success m xs 1 ≤ 1) :
    ¬ (Tendsto (fun m => commonRisk (worldLaw 0 m) (fun xs => success m xs 0)) atTop (𝓝 0) ∧
       Tendsto (fun m => commonRisk (worldLaw 1 m) (fun xs => success m xs 1)) atTop (𝓝 0)) := by
  exact FastMulRFS.nonidentical_selector_obstruction success hb hs

/-- Lemma 8: terminal copy subtrees contribute no informative cuts. -/
theorem bd_monochromatic_cuts (a : α) (t : BDTree α)
    (ht : t.taxa ⊆ {a}) (outside : Finset α) : t.cuts outside = ∅ := by
  exact FastMulRFS.bd_monochromatic_cuts a t ht outside

/-- Lemma 8: literal capped-history compression equals a pruning. -/
theorem boundary_compression_erasure {s : GeneTree α}
    (h : BoundaryHistory s) (outside : Finset α) :
    h.observed.cuts outside = h.erased.cuts outside := by
  exact FastMulRFS.boundary_compression_erasure h outside

/-- Lemma 8: the erased history is a loss-only species pruning. -/
theorem boundary_erasure_prunes {s : GeneTree α} (h : BoundaryHistory s) :
    BDPrunes h.erased s := by
  exact FastMulRFS.boundary_erasure_prunes h

/-- Lemma 8: complete capped histories are full witnesses. -/
theorem boundary_complete_compression {s : GeneTree α} (h : BoundaryHistory s)
    (hc : h.Complete) : h.observed.cuts ∅ = (BDTree.ofSpecies s).cuts ∅ := by
  exact FastMulRFS.boundary_complete_compression h hc

/-- Theorem 9: the no-loss geometric ratio is in the unit interval. -/
theorem bd_noLoss_ratio_bounds (e : BDEdge) (he : e.Valid) :
    0 ≤ bdNoLossRatio e ∧ bdNoLossRatio e < 1 := by
  exact FastMulRFS.bd_noLoss_ratio_bounds e he

/-- Theorem 9: no-loss PGF sums all endpoint copy counts. -/
theorem bd_noLoss_geometric (e : BDEdge) (he : e.Valid)
    (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑' k : ℕ, bdNoEvent e*(bdNoLossRatio e)^k*z^(k+1)) = bdNoLoss e z := by
  exact FastMulRFS.bd_noLoss_geometric e he z hz hz1

/-- Theorem 9: local recurrences derived from endpoint count sums. -/
theorem bd_endpoint_recursion (e : BDEdge) (count lossFree : ℕ → ℝ)
    (c : BDValues) (h0 : count 0 = bdP0 e) (h1 : count 1 = bdP1 e)
    (hf0 : lossFree 0 = 0) (hf1 : lossFree 1 = bdNoEvent e)
    (hpgf : (∑' k, lossFree k*c.noLoss^k) = bdNoLoss e c.noLoss) :
    bdEndpointValues count lossFree c = bdBranchValues e c := by
  exact FastMulRFS.bd_endpoint_recursion e count lossFree c h0 h1 hf0 hf1 hpgf

/-- Theorem 9: finite-tree assembly from classical edge identities and branching. -/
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
  exact FastMulRFS.bd_recursion_from_endpoints values count lossFree h0 h1 hf0 hf1 hpgf hrange hleaf hbranch model hvalid

/-- Theorem 9: independent lineage continuation probabilities multiply. -/
theorem familyExpectation_all (μ : FamilyLaw Ω) (P : Ω → Prop) (k : ℕ) :
    familyExpectation (List.replicate k μ)
      (fun xs => indicator (∀ x ∈ xs, P x)) = (eventMass μ P)^k := by
  exact FastMulRFS.familyExpectation_all μ P k

/-- Theorem 9: explicit witness and adverse probability bounds. -/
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
  exact FastMulRFS.bd_event_probability_bounds μ obs A K F W hK hF hW v hU hV hJ hI

/-- Theorem 9: the parameter bounds form a valid categorical law. -/
theorem bd_event_bounds_valid (μ : FamilyLaw Ω) (K F W : Ω → Prop)
    (hWK : ∀ x, W x → K x) (v : BDValues)
    (hU : eventMass μ K = v.capped) (hV : eventMass μ F = v.noLoss)
    (hJ : eventMass μ W = v.witness)
    (hI : eventMass μ (fun x => K x ∧ F x) = v.overlap) :
    (Rates.mk v.witness (bdAdverseBound v)).Valid := by
  exact FastMulRFS.bd_event_bounds_valid μ K F W hWK v hU hV hJ hI

/-- Theorem 9: parameter-only finite-sample estimator bound. -/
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
  exact FastMulRFS.estimator_parameter_tilt obs A select hcard hopt μ J Q z hp hq hz hz1 m

/-- Theorem 9: computable birth-death region implies estimator consistency. -/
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
  exact FastMulRFS.birth_death_rate_consistency obs A select hcard hopt μ model _hvalid K F W hK hF hW hU hV hJ hI hmargin

/-- Theorem 10: exact normalized ascertainment law. -/
theorem conditioned_event_mass (μ : FamilyLaw Ω) (accept P : Ω → Prop)
    (ha : 0 < eventMass μ accept) :
    eventMass (conditionedLaw μ accept ha) P =
      eventMass μ (fun x => accept x ∧ P x)/eventMass μ accept := by
  exact FastMulRFS.conditioned_event_mass μ accept P ha

/-- Theorem 10: accepted-family witness and adverse bounds. -/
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
  exact FastMulRFS.conditioned_probability_bounds μ obs A accept W ha hWA hWF Q hQ

/-- Theorem 10: consistency survives witness-preserving ascertainment. -/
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
  exact FastMulRFS.conditioned_parameter_consistency obs A select hcard hopt μ accept W ha hWA hWF Q hQ hmargin

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem candidate_split_sets :
    trueSplits = {{{0,6},{1,2,3,4,5}},{{0,1,6},{2,3,4,5}},
      {{0,1,2,6},{3,4,5}},{{0,1,2,3,6},{4,5}}} ∧
    rivalSplits = {{{0,6},{1,2,3,4,5}},{{0,1,6},{2,3,4,5}},
      {{0,1,4,5,6},{2,3}},{{0,1,2,3,6},{4,5}}} := by
  exact FastMulRFS.Counterexample.candidate_split_sets

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem candidate_one_split :
    (trueSplits \ rivalSplits).card = 1 ∧
    (rivalSplits \ trueSplits).card = 1 := by
  exact FastMulRFS.Counterexample.candidate_one_split

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem score_difference_bounds (o : Observation Split) :
    -1 ≤ scoreDifference o ∧ scoreDifference o ≤ 1 := by
  exact FastMulRFS.Counterexample.score_difference_bounds o

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem partial_split_histograms :
    ∀ R : Finset Taxon, R ⊆ ingroup → R.card ≤ 5 →
      (restricted trueSplits R).card = (restricted rivalSplits R).card ∧
      (∀ s ∈ restricted trueSplits R, hasPair s) ∧
      (∀ s ∈ restricted rivalSplits R, hasPair s) := by
  exact FastMulRFS.Counterexample.partial_split_histograms

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem yule_six_counts :
    yuleSix.length = 2700 ∧ sixCount splitTwo false = 396 ∧
    sixCount splitThree false = 216 ∧ sixCount cladeTwo true = 360 ∧
    sixCount cladeThree true = 135 := by
  exact FastMulRFS.Counterexample.yule_six_counts

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem rival_complete_count : rivalCount = 2 := by
  exact FastMulRFS.Counterexample.rival_complete_count

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem yule_six_probabilities :
    (sixCount splitTwo false : ℚ) / yuleSix.length = 11/75 ∧
    (sixCount splitThree false : ℚ) / yuleSix.length = 2/25 ∧
    (sixCount cladeTwo true : ℚ) / yuleSix.length = 2/15 ∧
    (sixCount cladeThree true : ℚ) / yuleSix.length = 1/20 := by
  exact FastMulRFS.Counterexample.yule_six_probabilities

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem six_distinct_signal :
    (Nat.factorial 6 : ℝ)/6^6*((11/75 : ℝ)-2/25) = 1/972 ∧
    (Nat.factorial 6 : ℝ)/6^6*((2/15 : ℝ)-1/20) = 5/3888 ∧
    (1/972 : ℝ) < 5/3888 := by
  exact FastMulRFS.Counterexample.six_distinct_signal

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem partial_exchangeable_cancellation (μ : FamilyLaw Ω) (P : Ω → Prop)
    (obs : Ω → Observation Split) (present : Ω → Finset Taxon)
    (hsmall : ∀ x, P x → present x ⊆ ingroup ∧ (present x).card ≤ 5)
    (hvalid : ∀ x, P x → ValidAt (obs x) (present x))
    (hmarg : ∀ R : Finset Taxon, R ⊆ ingroup → R.card ≤ 5 → ∃ κ : ℝ,
      ∀ s, s ∈ restricted trueSplits R ∪ restricted rivalSplits R →
        sliceMarginal μ (fun x => P x ∧ present x = R) obs s = κ) :
    (∑ x, μ.mass x*(if P x then (scoreDifference (obs x) : ℝ) else 0)) = 0 := by
  exact FastMulRFS.Counterexample.partial_exchangeable_cancellation μ P obs present hsmall hvalid hmarg

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem full_six_score_difference (o : Observation Split) (h : ValidAt o ingroup) :
    (scoreDifference o : ℝ) = indicator (splitTwo ∈ o.splits) -
      indicator (splitThree ∈ o.splits) := by
  exact FastMulRFS.Counterexample.full_six_score_difference o h

/-- Lemma 11: concrete split geometry and six-tip YHK counts. -/
theorem full_six_expectation (μ : FamilyLaw Ω) (P : Ω → Prop)
    (obs : Ω → Observation Split) (t r : ℝ)
    (hvalid : ∀ x, P x → ValidAt (obs x) ingroup)
    (hTwo : sliceMarginal μ P obs splitTwo =
      t*(1-r)*r^5*((Nat.factorial 6 : ℝ)/6^6)*((sixCount splitTwo false : ℝ)/yuleSix.length))
    (hThree : sliceMarginal μ P obs splitThree =
      t*(1-r)*r^5*((Nat.factorial 6 : ℝ)/6^6)*((sixCount splitThree false : ℝ)/yuleSix.length)) :
    (∑ x, μ.mass x*(if P x then (scoreDifference (obs x) : ℝ) else 0)) =
      t*(1-r)*r^5/972 := by
  exact FastMulRFS.Counterexample.full_six_expectation μ P obs t r hvalid hTwo hThree

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem multiple_species_bound (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    multipleSpecies s ≤ 15*s^2 := by
  exact FastMulRFS.Counterexample.multiple_species_bound s hs hs1

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem defect_bound (a s g : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    defectProbability a s g ≤ 15*s^2/a+g := by
  exact FastMulRFS.Counterexample.defect_bound a s g ha ha1 hs hs1 hg hg1

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem thinning_pgf_decomposition (a u z : ℝ)
    (hD : thinningDen a u ≠ 0) (hz : 1-thinningRatio a u*z ≠ 0) :
    geometricPGF a (1-u+u*z) = thinningZero a u +
      thinningPositive a u*(1-thinningRatio a u)*z/(1-thinningRatio a u*z) := by
  exact FastMulRFS.Counterexample.thinning_pgf_decomposition a u z hD hz

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem thinning_tail (a u : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) (k : ℕ) :
    (∑' j : ℕ, thinningMass a u (j+k)) =
      thinningPositive a u*thinningRatio a u^k := by
  exact FastMulRFS.Counterexample.thinning_tail a u ha ha1 hu hu1 k

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem thinning_normalized (a u : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    thinningZero a u + ∑' j : ℕ, thinningMass a u j = 1 := by
  exact FastMulRFS.Counterexample.thinning_normalized a u ha ha1 hu hu1

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem parameter_thinning_bounds (C : ℝ) (hC : 10000 ≤ C) :
    4/C ≤ thinningPositive (birthParameter C) (exactlyOne (leafSurvival C)) ∧
    thinningPositive (birthParameter C) (exactlyOne (leafSurvival C)) ≤ 6/C ∧
    2/C ≤ thinningRatio (birthParameter C) (exactlyOne (leafSurvival C)) ∧
    thinningRatio (birthParameter C) (exactlyOne (leafSurvival C)) ≤ 6/C := by
  exact FastMulRFS.Counterexample.parameter_thinning_bounds C hC

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem coupling_parameter_identity (C : ℝ) (hC : 0 < C) :
    15*(leafSurvival C)^2/birthParameter C+outgroupSurvival C = 16/C^7 := by
  exact FastMulRFS.Counterexample.coupling_parameter_identity C hC

/-- Lemma 12: exact geometric thinning and defect bounds. -/
theorem parameter_defect_bound (C : ℝ) (hC : 10000 ≤ C) :
    defectProbability (birthParameter C) (leafSurvival C) (outgroupSurvival C) ≤ 16/C^7 := by
  exact FastMulRFS.Counterexample.parameter_defect_bound C hC

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem rival_witness_positive (C : ℝ) (hC : 10000 ≤ C) :
    0 < rivalWitnessLower C := by
  exact FastMulRFS.Counterexample.rival_witness_positive C hC

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem coupling_score_bound (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (bad : Ω → Prop)
    (heq : ∀ x, ¬ bad x → actual x = ideal x) :
    (∑ x, μ.mass x*(scoreDifference (ideal x) : ℝ))-2*eventMass μ bad ≤
      ∑ x, μ.mass x*(scoreDifference (actual x) : ℝ) := by
  exact FastMulRFS.Counterexample.coupling_score_bound μ actual ideal bad heq

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem ideal_score_assembly (μ : FamilyLaw Ω) (obs : Ω → Observation Split)
    (bucket : Ω → Fin 3) (t r : ℝ)
    (hpartial : (∑ x, μ.mass x*(if bucket x = 0 then
      (scoreDifference (obs x) : ℝ) else 0)) = 0)
    (hsix : (∑ x, μ.mass x*(if bucket x = 1 then
      (scoreDifference (obs x) : ℝ) else 0)) = t*(1-r)*r^5/972)
    (htail : eventMass μ (fun x => bucket x = 2) = t*r^6) :
    idealLower t r ≤ ∑ x, μ.mass x*(scoreDifference (obs x) : ℝ) := by
  exact FastMulRFS.Counterexample.ideal_score_assembly μ obs bucket t r hpartial hsix htail

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem counterexample_gap_bound (C t r e actual ideal : ℝ) (hC : 10000 ≤ C)
    (ht : 4/C ≤ t) (hr : 2/C ≤ r) (hrhi : r ≤ 6/C)
    (he : e ≤ 16/C^7) (hideal : idealLower t r ≤ ideal)
    (hcouple : ideal-2*e ≤ actual) :
    explicitGap C ≤ actual ∧ 0 < actual := by
  exact FastMulRFS.Counterexample.counterexample_gap_bound C t r e actual ideal hC ht hr hrhi he hideal hcouple

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem explicit_10000_gap :
    explicitGap 10000 = (3919 : ℝ)/75937500000000000000000000000 ∧
    0 < explicitGap 10000 := by
  exact FastMulRFS.Counterexample.explicit_10000_gap

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem adverse_event_cover (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (bad large : Ω → Prop)
    (heq : ∀ x, ¬ bad x → actual x = ideal x)
    (hsmall : ∀ x, ¬ large x → (ideal x).splits = ∅) :
    eventMass μ (fun x => ¬ Compatible trueSplits (actual x)) ≤
      eventMass μ large+eventMass μ bad := by
  exact FastMulRFS.Counterexample.adverse_event_cover μ actual ideal bad large heq hsmall

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem estimator_true_probability_bound (μ : FamilyLaw Ω)
    (obs : Ω → Observation Split) (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (obs x)) →
      listScore obs rivalSplits xs ≤ listScore obs (select xs) xs)
    (hmean : 0 < ∑ x, μ.mass x*(scoreDifference (obs x) : ℝ)) (m : ℕ) :
    familyExpectation (List.replicate m μ) (fun xs => indicator (select xs = trueSplits)) ≤
      (rationalFactor (categoricalRates μ (fun x => scoreCategory (obs x))).p
        (categoricalRates μ (fun x => scoreCategory (obs x))).q)^m +
      (1-eventMass μ (fun x => FullWitness rivalSplits (obs x)))^m := by
  exact FastMulRFS.Counterexample.estimator_true_probability_bound μ obs select hopt hmean m

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem estimator_iid_inconsistent (μ : FamilyLaw Ω)
    (obs : Ω → Observation Split) (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (obs x)) →
      listScore obs rivalSplits xs ≤ listScore obs (select xs) xs)
    (hmean : 0 < ∑ x, μ.mass x*(scoreDifference (obs x) : ℝ))
    (hw : 0 < eventMass μ (fun x => FullWitness rivalSplits (obs x))) :
    Tendsto (fun m => familyExpectation (List.replicate m μ)
      (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  exact FastMulRFS.Counterexample.estimator_iid_inconsistent μ obs select hopt hmean hw

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem seven_taxon_positive_drift (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C) :
    explicitGap C ≤ ∑ x, μ.mass x*(scoreDifference (actual x) : ℝ) ∧
      0 < ∑ x, μ.mass x*(scoreDifference (actual x) : ℝ) := by
  exact FastMulRFS.Counterexample.seven_taxon_positive_drift μ actual ideal present bucket bad C hC hmodel

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem seven_taxon_small_adverse (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C) :
    eventMass μ (fun x => ¬ Compatible trueSplits (actual x)) ≤ adverseUpper C := by
  exact FastMulRFS.Counterexample.seven_taxon_small_adverse μ actual ideal present bucket bad C hC hmodel

/-- Theorem 13: finite-law counterexample transfer under the explicit classical pushforward contract. -/
theorem seven_taxon_inconsistent (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C)
    (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (actual x)) →
      listScore actual rivalSplits xs ≤ listScore actual (select xs) xs) :
    Tendsto (fun m => familyExpectation (List.replicate m μ)
      (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  exact FastMulRFS.Counterexample.seven_taxon_inconsistent μ actual ideal present bucket bad C hC hmodel select hopt

/-- Theorem 14: no absolute adverse-probability threshold under the explicit model-family contract. -/
theorem retained_adverse_bound (C q accept : ℝ) (hC : 10000 ≤ C)
    (hq0 : 0 ≤ q) (hq : q ≤ adverseUpper C) (ha : 4/C ≤ accept) :
    q/accept ≤ retainedAdverseUpper C := by
  exact FastMulRFS.Counterexample.retained_adverse_bound C q accept hC hq0 hq ha

/-- Theorem 14: no absolute adverse-probability threshold under the explicit model-family contract. -/
theorem retained_adverse_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 10000 ≤ C ∧ retainedAdverseUpper C < ε := by
  exact FastMulRFS.Counterexample.retained_adverse_vanishes

/-- Theorem 14: no absolute adverse-probability threshold under the explicit model-family contract. -/
theorem conditioned_score_difference (μ : FamilyLaw Ω)
    (obs : Ω → Observation Split) (accept : Ω → Prop)
    (ha : 0 < eventMass μ accept)
    (hz : ∀ x, ¬ accept x → scoreDifference (obs x) = 0) :
    (∑ x, (conditionedLaw μ accept ha).mass x*(scoreDifference (obs x) : ℝ)) =
      (∑ x, μ.mass x*(scoreDifference (obs x) : ℝ))/eventMass μ accept := by
  exact FastMulRFS.Counterexample.conditioned_score_difference μ obs accept ha hz

/-- Theorem 14: no absolute adverse-probability threshold under the explicit model-family contract. -/
theorem retained_seven_taxon_inconsistent (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (present : Ω → Finset Taxon)
    (bucket : Ω → Fin 3) (bad : Ω → Prop) (C : ℝ) (hC : 10000 ≤ C)
    (hmodel : SingletonYHKContract μ actual ideal present bucket bad C)
    (accept : Ω → Prop) (ha : 0 < eventMass μ accept)
    (haccept : 4/C ≤ eventMass μ accept)
    (hzero : ∀ x, ¬ accept x → scoreDifference (actual x) = 0)
    (hW : ∀ x, FullWitness rivalSplits (actual x) → accept x)
    (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (actual x)) →
      listScore actual rivalSplits xs ≤ listScore actual (select xs) xs) :
    eventMass (conditionedLaw μ accept ha) (fun x => ¬ Compatible trueSplits (actual x)) ≤
        retainedAdverseUpper C ∧
      Tendsto (fun m => familyExpectation (List.replicate m (conditionedLaw μ accept ha))
        (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  exact FastMulRFS.Counterexample.retained_seven_taxon_inconsistent μ actual ideal present bucket bad C hC hmodel accept ha haccept hzero hW select hopt

/-- Theorem 14: no absolute adverse-probability threshold under the explicit model-family contract. -/
theorem no_absolute_adverse_threshold
    (μ : ℝ → FamilyLaw Ω) (actual ideal : ℝ → Ω → Observation Split)
    (present : ℝ → Ω → Finset Taxon) (bucket : ℝ → Ω → Fin 3)
    (bad accept : ℝ → Ω → Prop)
    (hmodel : ∀ C, 10000 ≤ C →
      SingletonYHKContract (μ C) (actual C) (ideal C) (present C) (bucket C) (bad C) C)
    (ha : ∀ C, 0 < eventMass (μ C) (accept C))
    (haccept : ∀ C, 10000 ≤ C → 4/C ≤ eventMass (μ C) (accept C))
    (hzero : ∀ C x, ¬ accept C x → scoreDifference (actual C x) = 0)
    (hW : ∀ C x, FullWitness rivalSplits (actual C x) → accept C x)
    (select : ℝ → List Ω → Finset Split)
    (hopt : ∀ C xs, (∃ x ∈ xs, FullWitness rivalSplits (actual C x)) →
      listScore (actual C) rivalSplits xs ≤ listScore (actual C) (select C xs) xs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 10000 ≤ C ∧
      eventMass (conditionedLaw (μ C) (accept C) (ha C))
        (fun x => ¬ Compatible trueSplits (actual C x)) < ε ∧
      Tendsto (fun m => familyExpectation
        (List.replicate m (conditionedLaw (μ C) (accept C) (ha C)))
        (fun xs => indicator (select C xs = trueSplits))) atTop (𝓝 0) := by
  exact FastMulRFS.Counterexample.no_absolute_adverse_threshold μ actual ideal present bucket bad accept hmodel ha haccept hzero hW select hopt

/-- Lemma 16. Sign of the filtered clade margin for every tip count. -/
theorem marked_clade_margin (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 2) :
    (if m = 6 then 5 else 0 : ℝ) ≤
    ((markedClade m 6 2 : ℝ) - markedClade m 6 3) +
    a * ((markedClade m 4 2 : ℝ) - markedClade m 4 3) +
    b * ((markedClade m 5 2 : ℝ) - markedClade m 5 3) := by
  exact FastMulRFS.Counterexample.marked_clade_margin m a b ha ha' hb hb'

/-- Lemma 16. Restricted candidate splits with the outgroup present. -/
theorem coverage_restrictions (R : Finset Taxon) (hg : 6 ∈ R) :
    (R ∉ informativeSets ∧ restricted rivalSplits R = restricted trueSplits R) ∨
    ((R ∈ informativeSets ∨ (2 ∈ R ∧ 3 ∈ R ∧ (4 ∈ R ↔ 5 ∉ R))) ∧
     restricted rivalSplits R \ restricted trueSplits R = {projectSplit R cladeTwo} ∧
     restricted trueSplits R \ restricted rivalSplits R = {projectSplit R cladeThree}) := by
  exact FastMulRFS.Counterexample.coverage_restrictions R hg

open Finset

/-- Theorem 15. Integrated margin in a thinned marked genealogy. -/
theorem coverage_ideal_margin {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hkeep : keep univ)
    (hfactor : ∀ j, 0 ≤ cladeFactor C j) :
    5 * cladeFactor C 5 ≤ ∑ x, μ.mass x * indicator (keep (marks x)) *
      (scoreDifference (ideal x) : ℝ) := by
  exact FastMulRFS.Counterexample.coverage_ideal_margin μ actual ideal seen marks bad C h keep hkeep hfactor

/-- Theorem 15. Bounds for multi-species copies and missing species. -/
theorem dense_defect_and_absence (C : ℝ) (hC : 1000000 ≤ C) :
    defectProbability (denseBirth C) (denseSurvival C) 0 ≤ 15/C^2 ∧
    geometricPGF (denseBirth C) (1-denseSurvival C) ≤ 1/C := by
  exact FastMulRFS.Counterexample.dense_defect_and_absence C hC

/-- Theorem 15. Bounds for the thinned geometric law. -/
theorem dense_mass_bounds (C : ℝ) (hC : 1000000 ≤ C) :
    (∀ j, 0 ≤ denseMass C j ∧ denseMass C j ≤ 1/C) ∧
    1/(14*C) ≤ denseMass C 5 := by
  exact FastMulRFS.Counterexample.dense_mass_bounds C hC

/-- Theorem 15. Summation of the visible split probability bound. -/
theorem dense_visibility_bound (C : ℝ) (hC : 1000000 ≤ C) (v : ℕ → ℝ) (q : ℝ)
    (mass : HasSum (fun j => denseMass C j * v j) q)
    (envelope : ∀ j, v j ≤ 128 * (j+1) * (5/6 : ℝ)^(j+1)) :
    q ≤ 3840/C := by
  exact FastMulRFS.Counterexample.dense_visibility_bound C hC v q mass envelope

/-- Theorem 15. Acceptance of complete families. -/
theorem coverage_acceptance {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (hC : 1000000 ≤ C)
    (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hk : keep univ) :
    1 - 7/C ≤ eventMass μ (fun x => keep (seen x)) ∧
    0 < eventMass μ (fun x => keep (seen x)) := by
  exact FastMulRFS.Counterexample.coverage_acceptance μ actual ideal seen marks bad C hC h keep hk

/-- Theorem 15. Positive score difference under species filtering. -/
theorem coverage_actual_margin {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (hC : 1000000 ≤ C)
    (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hk : keep univ) :
    1/(20000*C) ≤ ∑ x, μ.mass x * indicator (keep (seen x)) *
      (scoreDifference (actual x) : ℝ) := by
  exact FastMulRFS.Counterexample.coverage_actual_margin μ actual ideal seen marks bad C hC h keep hk

/-- Theorem 15. Adverse probability and estimator exclusion under species filtering. -/
theorem coverage_filtered_failure {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) (hC : 1000000 ≤ C)
    (h : CoverageContract μ actual ideal seen marks bad C)
    (keep : Finset Taxon → Prop) (hk : keep univ)
    (ha : 0 < eventMass μ (fun x => keep (seen x)))
    (select : List Ω → Finset Split)
    (hopt : ∀ xs, (∃ x ∈ xs, FullWitness rivalSplits (actual x)) →
      listScore actual rivalSplits xs ≤ listScore actual (select xs) xs) :
    eventMass (conditionedLaw μ (fun x => keep (seen x)) ha)
        (fun x => ¬ Compatible trueSplits (actual x)) ≤ 4000/C ∧
    Tendsto (fun m => familyExpectation (List.replicate m
        (conditionedLaw μ (fun x => keep (seen x)) ha))
      (fun xs => indicator (select xs = trueSplits))) atTop (𝓝 0) := by
  exact FastMulRFS.Counterexample.coverage_filtered_failure μ actual ideal seen marks bad C hC h keep hk ha select hopt

end FastMulRFSChallenge
