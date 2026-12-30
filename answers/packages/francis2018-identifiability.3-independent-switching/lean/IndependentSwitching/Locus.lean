module

public import IndependentSwitching.Collisions

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {r : ℕ}

/-- `thm:locus` Nonnegative costs and signs give a unique rate vector with the prescribed fresh subset. -/
theorem prescribed_rates (U : Set (Fin r)) (b : Kept U → Bool) (t : Kept U → ℝ)
    (ht : ∀ i, 0 ≤ t i) : ∃! p : Switches r, rateData U b t p := by
  let f := fun i : Fin r => if h : i ∉ U then costRate (b ⟨i,h⟩) (t ⟨i,h⟩) else 1/2
  have hv (i : Kept U) : f i = costRate (b i) (t i) := by
    unfold f
    rw [dite_eq_left i.property]
  have hh (i : Fin r) (hi : i ∈ U) : f i = 1/2 := by
    unfold f
    rw [dite_eq_right (not_not.mpr hi)]
  have hs (i : Fin r) : 0 ≤ f i ∧ f i ≤ 1 := by
    by_cases hi : i ∈ U
    · rw [hh i hi]
      norm_num
    · rw [show f i = _ from hv ⟨i,hi⟩]
      have h := cost_coordinate (b ⟨i,hi⟩) _ (ht ⟨i,hi⟩)
      exact ⟨h.1,h.2.1⟩
  let p : Switches r := ⟨f,hs⟩
  have hU : freshSet p = U := by
    ext i
    change f i = 1/2 ↔ _
    refine ⟨fun h => ?_,hh i⟩
    by_contra hi
    exact (cost_coordinate (b ⟨i,hi⟩) _ (ht ⟨i,hi⟩)).2.2.1 ((hv ⟨i,hi⟩).symm.trans h)
  refine ⟨p,⟨hU,?_⟩,?_⟩
  · intro i
    change decide (1/2 < f i) = b i ∧ switchCost (f i) = t i
    rw [hv]
    exact (cost_coordinate (b i) _ (ht i)).2.2.2
  · rintro q ⟨hq,hb⟩
    apply Subtype.ext
    funext i
    change q.val i = f i
    by_cases hi : i ∈ U
    · rw [hh i hi]
      exact (show i ∈ freshSet q by rwa [hq])
    · let j : Kept U := ⟨i,hi⟩
      have hn : q.val i ≠ 1/2 := fun he => hi (show i ∈ U by rw [← hq]; exact he)
      have eq := (rate_coordinate (q.val i) (q.property i).1 (q.property i).2 hn).2.2.2
      rw [show f i = _ from hv j,← (hb j).1,← (hb j).2]
      exact eq.symm

/-- `thm:locus` Every admissible rate vector admits sign and cost data at its fresh subset. -/
theorem rate_data_exists (U : Set (Fin r)) (p : Switches r) (h : freshSet p = U) :
    ∃ (b : Kept U → Bool) (t : Kept U → ℝ), (∀ i, 0 ≤ t i) ∧ rateData U b t p := by
  subst U
  refine ⟨fun i => decide (1/2 < p.val i),fun i => switchCost (p.val i),?_,rfl,
    fun _ => ⟨rfl,rfl⟩⟩
  intro i
  exact (rate_coordinate _ (p.property i).1 (p.property i).2 i.property).1

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

/-- `thm:locus` For fixed fresh subsets the matching bijection is independent of the other rates. -/
theorem prescribed_matching (hk : 1 < Fintype.card A) (C B : Channel S a)
    (μ ν : Mutation A) (U : Set (Fin C.r)) (V : Set (Fin B.r)) :
    Set.range (maskedRow C μ U) = Set.range (maskedRow B ν V) ↔
    ∃! e, labelledMatch C B μ ν U V e := by
  have h := row_matching hk C B μ ν (frozen U) (frozen V)
  change Set.range (maskedRow C μ (freshSet (frozen U))) =
    Set.range (maskedRow B ν (freshSet (frozen V))) ↔
    ∃! e, labelledMatch C B μ ν (freshSet (frozen U)) (freshSet (frozen V)) e at h
  rwa [fresh_frozen,fresh_frozen] at h

/-- `thm:locus` A fixed matching yields a parity system and a homogeneous real linear system for the entire locus. -/
theorem collision_locus (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (k l : K) (μ ν : Mutation A) (U : Set (Fin (D k).r)) (V : Set (Fin (D l).r))
    (e : (Kept U → Bool) ≃ (Kept V → Bool)) (he : labelledMatch (D k) (D l) μ ν U V e)
    (b : Kept U → Bool) (t : Kept U → ℝ) (c : Kept V → Bool) (s : Kept V → ℝ)
    (p : Switches (D k).r) (q : Switches (D l).r)
    (hp : rateData U b t p) (hq : rateData V c s q) :
    SameWordLaw (familyModel D ⟨k,μ,p⟩) (familyModel D ⟨l,ν,q⟩) ↔
      homogeneousSystem b t c s e := by
  obtain ⟨rfl,hp⟩ := hp
  obtain ⟨rfl,hq⟩ := hq
  have hr : matchRows (D k) (D l) μ ν p q e := he
  have hs : rateEquations (retainedRate p) (retainedRate q) e ↔ homogeneousSystem b t c s e := by
    have hv (i : Kept (freshSet p)) : b i = true ↔ 1/2 < retainedRate p i := by
      rw [← (hp i).1,decide_eq_true_eq]
      rfl
    have hw (i : Kept (freshSet q)) : c i = true ↔ 1/2 < retainedRate q i := by
      rw [← (hq i).1,decide_eq_true_eq]
      rfl
    have ht (i : Persistent p) : switchCost (retainedRate p i) = t i := (hp i).2
    have hu (i : Persistent q) : switchCost (retainedRate q i) = s i := (hq i).2
    simp only [rateEquations,switchParity,costSum,homogeneousSystem,hv,hw,ht,hu]
    rfl
  rw [collision_test hk,← hs]
  constructor
  · rintro ⟨f,hf,hf'⟩
    have hu : f = e := Equiv.ext (fun x =>
      conditioned_separation hk _ _ _ ((hf x).symm.trans (hr x)))
    subst f
    exact hf'
  · exact fun h => ⟨e,hr,h⟩

end IndependentSwitching
