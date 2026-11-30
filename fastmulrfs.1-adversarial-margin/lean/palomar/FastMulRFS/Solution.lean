import FastMulRFS.Main

/-! Exact matching target statements, discharged by the source-reviewed proof modules. -/

open scoped BigOperators
open Filter Topology
open FastMulRFS

namespace FastMulRFSChallenge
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
    (o : ι → Observation β) (A Σ : Finset β)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hΣ : ContainsComplete I o Σ)
    (hcover : ∀ s ∈ A, badMass I w o A < splitMass I w o A s) : A ⊆ Σ := by
  exact FastMulRFS.truth_in_search_space I w o A Σ hw hΣ hcover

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
    {{{0,1},{2,3}} : Finset (Finset (Fin 4))} := by
  exact FastMulRFS.species0_splits

/-- Proposition 6: second literal species quartet. -/
theorem species1_splits : GeneTree.splits species1 =
    {{{0,2},{1,3}} : Finset (Finset (Fin 4))} := by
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

end FastMulRFSChallenge
