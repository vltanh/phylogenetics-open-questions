import ClosedSets.Defs

namespace ClosedSets
variable {α : Type*} [DecidableEq α]

theorem compatible_resolved_swap (A : Finset α) (a b c : α) :
    compatible A (Triplet.resolved a b c) ↔ compatible A (Triplet.resolved b a c) := by
  simp only [compatible]
  tauto

theorem compatible_star_swap (A : Finset α) (a b c : α) :
    compatible A (Triplet.star a b c) ↔ compatible A (Triplet.star b a c) := by
  simp only [compatible]
  tauto

theorem compatible_star_rotate (A : Finset α) (a b c : α) :
    compatible A (Triplet.star a b c) ↔ compatible A (Triplet.star b c a) := by
  simp only [compatible]
  tauto

/-- Paper Proposition 2.1: exact local equivalence, with arbitrary coexistence. -/
theorem expandOne_compatible_iff (A : Finset α) (t : Triplet α) :
    (∀ u ∈ expandOne t, compatible A u) ↔ compatible A t := by
  cases t <;> simp [expandOne, compatible] <;> tauto

/-- Paper Theorem 2.2(a); no density or validity assumption is needed. -/
theorem closed_expand_iff (R : Finset (Triplet α)) (A : Finset α) :
    Closed (expand R) A ↔ Closed R A := by
  constructor
  · intro h t ht
    apply (expandOne_compatible_iff A t).mp
    intro u hu
    exact h u (Finset.mem_biUnion.mpr ⟨t, ht, hu⟩)
  · intro h u hu
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
    exact (expandOne_compatible_iff A t).mpr (h t ht) u hut

theorem sn_expand_iff (U : Finset α) (R : Finset (Triplet α)) (A : Finset α) :
    SN U (expand R) A ↔ SN U R A := by
  simp only [SN, closed_expand_iff]

/-- Complete output family, rather than only one implication. -/
theorem snFamily_expand (U : Finset α) (R : Finset (Triplet α)) :
    SNFamily U (expand R) = SNFamily U R := by
  ext A
  exact sn_expand_iff U R A

/-- Paper Theorem 2.2(b): every seed closure is preserved, even without density. -/
theorem closure_expand (U : Finset α) (R : Finset (Triplet α)) (S : Finset α) :
    closure U (expand R) S = closure U R S := by
  ext x
  simp only [closure, Set.mem_setOf_eq, closed_expand_iff]

theorem firstResolution_mem (t : Triplet α) : firstResolution t ∈ expandOne t := by
  cases t <;> simp [firstResolution, expandOne]

theorem firstResolution_support (t : Triplet α) :
    support (firstResolution t) = support t := by
  cases t <;> rfl

theorem expansion_support {t u : Triplet α} (hu : u ∈ expandOne t) :
    support u = support t := by
  cases t with
  | resolved a b c =>
      simp only [expandOne, Finset.mem_singleton] at hu
      subst u
      rfl
  | star a b c =>
      simp only [expandOne, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> subst u
      · rfl
      · ext x
        simp [support]
        tauto
      · ext x
        simp [support]
        tauto

theorem expansion_distinct {t u : Triplet α}
    (ht : distinct t) (hu : u ∈ expandOne t) : distinct u := by
  cases t with
  | resolved a b c =>
      simp only [expandOne, Finset.mem_singleton] at hu
      subst u
      exact ht
  | star a b c =>
      simp only [expandOne, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> subst u <;> simp only [distinct] at *
      · exact ht
      · exact ⟨ht.2.1, ht.1, Ne.symm ht.2.2⟩
      · exact ⟨ht.2.2, Ne.symm ht.1, Ne.symm ht.2.1⟩

theorem valid_expand (U : Finset α) (R : Finset (Triplet α))
    (h : Valid U R) : Valid U (expand R) := by
  intro u hu
  obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hd, hs⟩ := h t ht
  refine ⟨expansion_distinct hd hut, ?_⟩
  rw [expansion_support hut]
  exact hs

/-- Paper Theorem 2.2(c). -/
theorem dense_expand (U : Finset α) (R : Finset (Triplet α))
    (h : Dense U R) : Dense U (expand R) := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨t, ht, hsupport⟩ := h a ha b hb c hc hab hac hbc
  refine ⟨firstResolution t, Finset.mem_biUnion.mpr
    ⟨t, ht, firstResolution_mem t⟩, ?_⟩
  exact (firstResolution_support t).trans hsupport

theorem binary_expand (R : Finset (Triplet α)) : Binary (expand R) := by
  intro u hu
  obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
  cases t with
  | resolved a b c =>
      simp only [expandOne, Finset.mem_singleton] at hut
      exact ⟨a, b, c, hut⟩
  | star a b c =>
      simp only [expandOne, Finset.mem_insert, Finset.mem_singleton] at hut
      rcases hut with h | h | h
      · exact ⟨a, b, c, h⟩
      · exact ⟨a, c, b, h⟩
      · exact ⟨b, c, a, h⟩

/-- The formal adapter for a credited binary SN-tree engine. The engine's
published correctness theorem is an explicit premise, not a proof of that engine. -/
theorem transport_binary_engine (U : Finset α)
    (engine : Finset (Triplet α) → Set (Finset α))
    (hengine : ∀ R, Valid U R → Dense U R → Binary R →
      engine R = SNFamily U R)
    (R : Finset (Triplet α)) (hv : Valid U R) (hd : Dense U R) :
    engine (expand R) = SNFamily U R := by
  rw [hengine (expand R) (valid_expand U R hv) (dense_expand U R hd)
    (binary_expand R), snFamily_expand]

end ClosedSets
