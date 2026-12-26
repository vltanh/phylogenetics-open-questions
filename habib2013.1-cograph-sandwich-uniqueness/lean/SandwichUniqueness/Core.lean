module

public import SandwichUniqueness.Defs

@[expose] public section

namespace SandwichUniqueness

variable {α : Type*} [DecidableEq α]

/-- Finite descent: every member of a finite-set family contains a minimal member. -/
theorem minimal_below (P : Finset α → Prop) (L U S : Finset α)
    (hs : Feasible P L U S) :
    ∃ M, Minimal P L U M ∧ M ⊆ S := by
  classical
  revert hs
  refine Finset.strongInductionOn S ?_
  intro S ih hs
  by_cases hm : ∀ K, Feasible P L U K → K ⊆ S → S ⊆ K
  · exact ⟨S, ⟨hs, hm⟩, Finset.Subset.refl S⟩
  · push_neg at hm
    obtain ⟨K, hk, hks, hsk⟩ := hm
    have hlt : K ⊂ S := ⟨hks, hsk⟩
    obtain ⟨M, hM, hmk⟩ := ih K hlt hk
    exact ⟨M, hM, hmk.trans hks⟩

theorem core_subset_upper (P : Finset α → Prop) (L U : Finset α) :
    core P L U ⊆ U := by
  classical
  exact Finset.filter_subset _ _

theorem core_subset_feasible (P : Finset α → Prop) (L U H : Finset α)
    (hH : Feasible P L U H) : core P L U ⊆ H := by
  classical
  intro e he
  exact (Finset.mem_filter.mp he).2 H hH

theorem lower_subset_core (P : Finset α → Prop) (L U : Finset α)
    (hLU : L ⊆ U) : L ⊆ core P L U := by
  classical
  intro e he
  exact Finset.mem_filter.mpr ⟨hLU he, fun _ hH => hH.1 he⟩

/-- A feasible intersection is the least completion and the unique minimal one. -/
theorem core_feasible_iff_unique_minimal (P : Finset α → Prop)
    (L U : Finset α) :
    Feasible P L U (core P L U) ↔ ∃! H, Minimal P L U H := by
  classical
  constructor
  · intro hcore
    refine ⟨core P L U, ⟨hcore, ?_⟩, ?_⟩
    · intro K hK _
      exact core_subset_feasible P L U K hK
    · intro H hH
      apply Finset.Subset.antisymm
      · exact hH.2 _ hcore (core_subset_feasible P L U H hH.1)
      · exact core_subset_feasible P L U H hH.1
  · rintro ⟨M, hM, huniq⟩
    have hleast : ∀ H, Feasible P L U H → M ⊆ H := by
      intro H hH
      obtain ⟨K, hK, hKH⟩ := minimal_below P L U H hH
      have heq : K = M := huniq K hK
      simpa only [heq] using hKH
    have hMc : M ⊆ core P L U := by
      intro e he
      exact Finset.mem_filter.mpr
        ⟨hM.1.2.1 he, fun H hH => hleast H hH he⟩
    have heq : core P L U = M :=
      Finset.Subset.antisymm (core_subset_feasible P L U M hM.1) hMc
    simpa only [heq] using hM.1

theorem core_property_iff_unique_minimal (P : Finset α → Prop)
    (L U : Finset α) (hLU : L ⊆ U) :
    P (core P L U) ↔ ∃! H, Minimal P L U H := by
  constructor
  · intro hP
    exact (core_feasible_iff_unique_minimal P L U).mp
      ⟨lower_subset_core P L U hLU, core_subset_upper P L U, hP⟩
  · intro h
    exact ((core_feasible_iff_unique_minimal P L U).mpr h).2.2

/-- A given minimal completion is unique iff every one of its elements is forced. -/
theorem minimal_unique_iff_forced (P : Finset α → Prop)
    (L U M : Finset α) (hM : Minimal P L U M) :
    (∃! H, Minimal P L U H) ↔ M ⊆ core P L U := by
  constructor
  · intro hu
    have hc := (core_feasible_iff_unique_minimal P L U).mpr hu
    exact hM.2 _ hc (core_subset_feasible P L U M hM.1)
  · intro hMc
    have hEq : core P L U = M :=
      Finset.Subset.antisymm (core_subset_feasible P L U M hM.1) hMc
    apply (core_feasible_iff_unique_minimal P L U).mp
    simpa only [hEq] using hM.1

theorem solution_mono_upper (P : Finset α → Prop) (L U V : Finset α)
    (hUV : U ⊆ V) : HasSolution P L U → HasSolution P L V := by
  rintro ⟨H, hLH, hHU, hP⟩
  exact ⟨H, hLH, hHU.trans hUV, hP⟩

theorem equal_bounds_iff (P : Finset α → Prop) (K : Finset α) :
    HasSolution P K K ↔ P K := by
  constructor
  · rintro ⟨H, hKH, hHK, hP⟩
    have hEq : H = K := Finset.Subset.antisymm hHK hKH
    simpa only [hEq] using hP
  · intro hP
    exact ⟨K, Finset.Subset.refl K, Finset.Subset.refl K, hP⟩

/-- Omitting an edge is exactly feasibility with that edge removed from the upper bound. -/
theorem omission_iff (P : Finset α → Prop) (L U : Finset α) (e : α) :
    HasSolution P L (U.erase e) ↔
      ∃ H, Feasible P L U H ∧ e ∉ H := by
  constructor
  · rintro ⟨H, hLH, hHU, hP⟩
    refine ⟨H, ⟨hLH, hHU.trans (Finset.erase_subset e U), hP⟩, ?_⟩
    intro he
    exact Finset.not_mem_erase e U (hHU he)
  · rintro ⟨H, hH, he⟩
    refine ⟨H, hH.1, ?_, hH.2.2⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨by intro hxe; exact he (hxe ▸ hx), hH.2.1 hx⟩

theorem mem_core_iff_no_omission (P : Finset α → Prop)
    (L U : Finset α) (e : α) (he : e ∈ U) :
    e ∈ core P L U ↔ ¬ HasSolution P L (U.erase e) := by
  classical
  constructor
  · intro hc ho
    obtain ⟨H, hH, hn⟩ := (omission_iff P L U e).mp ho
    exact hn ((core_subset_feasible P L U H hH) hc)
  · intro ho
    apply Finset.mem_filter.mpr
    refine ⟨he, ?_⟩
    intro H hH
    by_contra hn
    exact ho ((omission_iff P L U e).mpr ⟨H, hH, hn⟩)

theorem oracle_false_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) : oracle L U = false ↔ ¬ HasSolution P L U := by
  have h := ho L U
  cases he : oracle L U <;> simp_all

theorem oracle_core_eq (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hLU : L ⊆ U) :
    oracleCore oracle L U = core P L U := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases Finset.mem_union.mp he with hl | hf
    · exact lower_subset_core P L U hLU hl
    · obtain ⟨hopt, hfalse⟩ := Finset.mem_filter.mp hf
      exact (mem_core_iff_no_omission P L U e
        (Finset.mem_sdiff.mp hopt).1).mpr
        ((oracle_false_iff P oracle ho L (U.erase e)).mp hfalse)
  · intro he
    by_cases hl : e ∈ L
    · exact Finset.mem_union_left _ hl
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      have hu := core_subset_upper P L U he
      exact ⟨Finset.mem_sdiff.mpr ⟨hu, hl⟩,
        (oracle_false_iff P oracle ho L (U.erase e)).mpr
          ((mem_core_iff_no_omission P L U e hu).mp he)⟩

theorem core_query_count (L U : Finset α) :
    (coreQueries L U).length = (U \ L).card + 1 := by
  simp [coreQueries, Nat.add_comm]

theorem classification_infeasible_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .infeasible ↔ ¬ HasSolution P L U := by
  classical
  by_cases hs : HasSolution P L U
  · have hot : oracle L U = true := (ho L U).mpr hs
    by_cases hp : P (oracleCore oracle L U) <;> simp [classify, hot, hs, hp]
  · have hot : ¬ oracle L U = true := by
      intro h
      exact hs ((ho L U).mp h)
    simp [classify, hot, hs]

theorem classification_unique_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .uniqueMinimal ↔ ∃! H, Minimal P L U H := by
  classical
  by_cases hs : HasSolution P L U
  · obtain ⟨H, hH⟩ := hs
    have hLU := hH.1.trans hH.2.1
    have hot : oracle L U = true := (ho L U).mpr ⟨H, hH⟩
    rw [← core_property_iff_unique_minimal P L U hLU]
    by_cases hp : P (core P L U) <;>
      simp [classify, hot, oracle_core_eq P oracle ho L U hLU, hp]
  · have hot : ¬ oracle L U = true := by
      intro h
      exact hs ((ho L U).mp h)
    have hn : ¬ ∃! H, Minimal P L U H := by
      rintro ⟨H, hH, _⟩
      exact hs ⟨H, hH.1⟩
    simp [classify, hot, hn]

theorem classification_ambiguous_iff (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) :
    classify P oracle L U = .ambiguous ↔
      HasSolution P L U ∧ ¬ P (core P L U) := by
  classical
  by_cases hs : HasSolution P L U
  · obtain ⟨H, hH⟩ := hs
    have hLU := hH.1.trans hH.2.1
    have hs : HasSolution P L U := ⟨H, hH⟩
    have hot : oracle L U = true := (ho L U).mpr hs
    by_cases hp : P (core P L U) <;>
      simp [classify, hot, oracle_core_eq P oracle ho L U hLU, hp, hs]
  · have hot : ¬ oracle L U = true := by
      intro h
      exact hs ((ho L U).mp h)
    simp [classify, hot, hs]

end SandwichUniqueness
