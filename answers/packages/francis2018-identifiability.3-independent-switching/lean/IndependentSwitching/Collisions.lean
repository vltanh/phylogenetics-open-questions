module

public import IndependentSwitching.Quartet
public import IndependentSwitching.Rates

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Finset

private theorem uniformMean_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : I → ℝ) :
    uniformMean f = uniformMean (fun j => f (e.symm j)) := by
  rw [uniformMean,uniformMean,uniformWeight,uniformWeight,Fintype.card_congr e]
  congr 1
  exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm

theorem fresh_frozen {r : ℕ} (U : Set (Fin r)) : freshSet (frozen U) = U := by
  ext i
  by_cases h : i ∈ U <;> norm_num [freshSet,frozen,h]

theorem retained_frozen {r : ℕ} (U : Set (Fin r)) (i : Persistent (frozen U)) :
    retainedRate (frozen U) i = 0 := by
  have h : (i : Fin r) ∉ freshSet (frozen U) := i.property
  rw [fresh_frozen] at h
  exact ite_eq_right h

private theorem unique_range_matching {I J R : Type*} (f : I → R) (g : J → R)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Set.range f = Set.range g ↔ ∃! e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro he
    have h (i : I) : ∃ j, g j = f i := by
      have hi : f i ∈ Set.range f := ⟨i,rfl⟩
      rwa [he] at hi
    choose m hm using h
    have hm' : Function.Bijective m := by
      constructor
      · intro i j hij
        apply hf
        rw [← hm,← hm,hij]
      · intro j
        have hj : g j ∈ Set.range f := he.symm ▸ Set.mem_range_self j
        obtain ⟨i,hi⟩ := hj
        exact ⟨i,hg ((hm i).trans hi)⟩
    exact ⟨Equiv.ofBijective m hm',fun i => (hm i).symm,
      fun e he' => Equiv.ext (fun i => hg ((he' i).symm.trans (hm i).symm))⟩
  · rintro ⟨e,he,_⟩
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,(he i).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e.symm j,(he _).trans (congrArg _ (e.apply_symm_apply _))⟩

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

theorem masked_conditioned (C : Channel S a) (μ : Mutation A) (p : Switches C.r)
    (b : Fin C.r → Bool) :
    maskedRow C μ (freshSet p) b = conditioned C μ p ((sortedBits p) b).1 := by
  funext s
  have hm (x : Persistent p → Bool) (y : Fresh p → Bool) :
      (fun i => if i ∈ freshSet p then joinBits p x y i else b i) =
        joinBits p ((sortedBits p) b).1 y := by
    funext i
    by_cases h : p.val i = 1/2
    · rw [ite_eq_left (show i ∈ freshSet p from h)]
      let j : Fresh p := ⟨i,not_not.mpr h⟩
      exact (join_fresh p x y j).trans (join_fresh p _ y j).symm
    · rw [ite_eq_right (show i ∉ freshSet p from h)]
      exact (join_persistent p ((sortedBits p) b).1 y ⟨i,h⟩).symm
  rw [maskedRow,uniformMean_reindex (sortedBits p),uniformMean_prod]
  change uniformMean (fun x => uniformMean (fun y =>
    (C.emission μ (fun i => if i ∈ freshSet p then joinBits p x y i else b i)).mass s)) = _
  simp only [hm,uniformMean_const]
  rfl

theorem masked_range (C : Channel S a) (μ : Mutation A) (p : Switches C.r) :
    Set.range (maskedRow C μ (freshSet p)) = Set.range (conditioned C μ p) := by
  ext s
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(masked_conditioned C μ p b).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨joinBits p x (fun _ => false),?_⟩
    rw [masked_conditioned,joinBits,Equiv.apply_symm_apply]

/-- `lem:match` The fresh subsets determine the row sets and matching is unique when they coincide. -/
theorem row_matching (hk : 1 < Fintype.card A) (C B : Channel S a)
    (μ ν : Mutation A) (p : Switches C.r) (q : Switches B.r) :
    Set.range (maskedRow C μ (freshSet p)) = Set.range (maskedRow B ν (freshSet q)) ↔
    ∃! e, matchRows C B μ ν p q e := by
  rw [masked_range,masked_range]
  exact unique_range_matching _ _ (conditioned_separation hk _ _ _) (conditioned_separation hk _ _ _)

private theorem exact_rows (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ φ : Parameters D) :
    SameWordLaw (familyModel D θ) (familyModel D φ) ↔
      ∃ e, matchRows (D θ.1) (D φ.1) θ.2.1 φ.2.1 θ.2.2 φ.2.2 e ∧
        ∀ x y, cubeTransition (retainedRate θ.2.2) x y =
          cubeTransition (retainedRate φ.2.2) (e x) (e y) := by
  obtain ⟨M,hE,hT,hM,hP,hS⟩ := persistent_model hk D θ
  obtain ⟨N,hF,hU,hN,hQ,hR⟩ := persistent_model hk D φ
  constructor
  · intro h
    have hl : SameWordLaw M N := fun w => (hM w).symm.trans ((h w).trans (hN w))
    obtain ⟨e,he,ht⟩ := hmm_identifiable M N hP hQ hS hR hl
    rw [hE,hF] at he
    rw [hT,hU] at ht
    exact ⟨e,fun x => funext (he x),ht⟩
  · rintro ⟨e,he,ht⟩ w
    have hl : SameWordLaw M N := law_transport M N e
      (fun i s => by rw [hE,hF]; exact congrFun (he i) s)
      (fun x y => by rw [hT,hU]; exact ht x y)
    exact (hM w).trans ((hl w).trans (hN w).symm)

/-- `thm:collision` A row match and its parity and cost equations classify equality of all word laws. -/
theorem collision_test (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ φ : Parameters D) :
    SameWordLaw (familyModel D θ) (familyModel D φ) ↔
      ∃ e, matchRows (D θ.1) (D φ.1) θ.2.1 φ.2.1 θ.2.2 φ.2.2 e ∧
        rateEquations (retainedRate θ.2.2) (retainedRate φ.2.2) e := by
  rw [exact_rows hk]
  exact exists_congr (fun e => and_congr_right (fun _ =>
    rate_equations _ _ (fun i => i.property) (fun j => j.property) e))

theorem collision_row_sets (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ φ : Parameters D)
    (h : SameWordLaw (familyModel D θ) (familyModel D φ)) :
    Set.range (maskedRow (D θ.1) θ.2.1 (freshSet θ.2.2)) =
      Set.range (maskedRow (D φ.1) φ.2.1 (freshSet φ.2.2)) := by
  obtain ⟨e,he,_⟩ := (collision_test hk D θ φ).mp h
  apply (row_matching hk _ _ _ _ _ _).mpr
  refine ⟨e,he,?_⟩
  intro f hf
  exact Equiv.ext (fun i =>
    conditioned_separation hk _ _ _ ((hf i).symm.trans (he i)))

/-- `thm:frozen` Matching row sets suffice by freezing every persistent bit in both channels. -/
theorem frozen_equivalence (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (k l : K) (μ ν : Mutation A) (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r)) :
    Set.range (maskedRow (D k) μ U) = Set.range (maskedRow (D l) ν V) ↔
    SameWordLaw (familyModel D ⟨k,μ,frozen U⟩) (familyModel D ⟨l,ν,frozen V⟩) := by
  constructor
  · intro h
    have hm := row_matching hk (D k) (D l) μ ν (frozen U) (frozen V)
    rw [fresh_frozen,fresh_frozen] at hm
    obtain ⟨e,he,_⟩ := hm.mp h
    apply (collision_test hk D _ _).mpr
    refine ⟨e,he,?_⟩
    change rateEquations (retainedRate (frozen U)) (retainedRate (frozen V)) e
    intro u v _
    have hc : switchCost 0 = 0 := by simp [switchCost]
    norm_num [switchParity,costSum,retained_frozen,hc]
  · intro h
    have he := collision_row_sets hk D _ _ h
    change Set.range (maskedRow (D k) μ (freshSet (frozen U))) =
      Set.range (maskedRow (D l) ν (freshSet (frozen V))) at he
    rwa [fresh_frozen,fresh_frozen] at he

/-- `thm:frozen` Row sets decide existence of any rate collision with prescribed fresh subsets. -/
theorem collision_exists (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (k l : K) (μ ν : Mutation A) (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r)) :
    (∃ (p : Switches (D k).r) (q : Switches (D l).r), freshSet p = U ∧ freshSet q = V ∧
        SameWordLaw (familyModel D ⟨k,μ,p⟩) (familyModel D ⟨l,ν,q⟩)) ↔
    Set.range (maskedRow (D k) μ U) = Set.range (maskedRow (D l) ν V) := by
  constructor
  · rintro ⟨p,q,rfl,rfl,h⟩
    exact collision_row_sets hk D _ _ h
  · intro h
    exact ⟨frozen U,frozen V,fresh_frozen U,fresh_frozen V,
      (frozen_equivalence hk D k l μ ν U V).mp h⟩

/-- `thm:candidates` Distinct fits with equal laws require different channels and exceptional fidelities on both sides. -/
theorem collision_candidates (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧
      ∀ θ φ : Parameters D, θ ≠ φ →
        SameWordLaw (familyModel D θ) (familyModel D φ) →
        θ.1 ≠ φ.1 ∧ fidelity θ.2.1 ∈ E ∧ fidelity φ.2.1 ∈ E := by
  obtain ⟨E,hE,hA,he⟩ := generic_parameters hk D pick m hd
  refine ⟨E,hE,hA,?_⟩
  intro θ φ hne h
  have ha : adjacentLaw D θ = adjacentLaw D φ := by
    funext s t
    rw [← channel_adjacent,← channel_adjacent,h]
  exact ⟨fun hm => hne (fixed_fibre hk D θ φ ha hm),Classical.byContradiction (fun hx => hne (he θ φ hx ha)),
    Classical.byContradiction (fun hx => hne (he φ θ hx ha.symm).symm)⟩

/-- `thm:candidates` Masked-row coincidences across distinct channels have only finitely many possible fidelity pairs. -/
theorem matched_candidates (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧
      ∀ (k l : K), k ≠ l → ∀ (μ ν : Mutation A)
        (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r)),
        Set.range (maskedRow (D k) μ U) = Set.range (maskedRow (D l) ν V) →
        fidelity μ ∈ E ∧ fidelity ν ∈ E := by
  obtain ⟨E,hE,hA,he⟩ := collision_candidates hk D pick m hd
  refine ⟨E,hE,hA,?_⟩
  intro k l hkl μ ν U V hm
  have hw := (frozen_equivalence hk D k l μ ν U V).mp hm
  exact (he _ _ (fun ht => hkl (congrArg Sigma.fst ht)) hw).2

end IndependentSwitching
