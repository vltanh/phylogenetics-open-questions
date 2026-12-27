module

public import ParsimonyMatching.Restriction

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s t u : Finset X} {f g : Finset (Finset X)}

lemma pair_compatible (hx : 5 ≤ Fintype.card X)
    (hs : s.card = 2) (ht : t.card = 2) (hne : s ≠ t) (hc : compatible s t) :
    Disjoint s t := by
  have hsub {u v : Finset X} (h : Disjoint (opposite u) v) : v ⊆ u := by
    intro x hx
    by_contra hn
    exact disjoint_left.mp h (mem_opposite.mpr hn) hx
  rcases hc with h|h|h|h
  · exact h
  · exact (hne (eq_of_subset_of_card_le (hsub h) (by omega)).symm).elim
  · exact (hne (eq_of_subset_of_card_le (hsub h.symm) (by omega))).elim
  have hle := card_le_card (hsub h)
  rw [card_opposite] at hle
  omega

variable {edges required full m : Finset (Finset X)}
variable {y : Finset X} {p : Finset (Finset ↥y)}

open Classical in
lemma feasible_matching (hx : 5 ≤ Fintype.card X) (hedge : ∀ p ∈ edges, p.card = 2)
    (hf : feasible required y p full) :
    edges.filter (displays full) ⊆ allowed edges required y p ∧
      isMatching (edges.filter (displays full)) := by
  classical
  constructor
  · intro u hu
    obtain ⟨h,h'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨h,fun t ht => display_comp hf.1.1 h' (hf.2.1 _ ht),
      projection_of_displays hf.2.2 h'⟩
  refine ⟨fun _ h => hedge _ (mem_filter.mp h).1,?_⟩
  intro u hu v hv hne
  exact pair_compatible hx (hedge _ (mem_filter.mp hu).1) (hedge _ (mem_filter.mp hv).1)
    hne (display_comp hf.1.1 (mem_filter.mp hu).2 (mem_filter.mp hv).2)

/-- `thm:matching` Every allowed matching lifts to a common feasible extension. -/
theorem matching_extension {X : Type} [Fintype X] [DecidableEq X]
    (edges required m : Finset (Finset X)) (y : Finset X)
    (p : Finset (Finset ↥y)) (hx : 5 ≤ Fintype.card X) (hy : 3 ≤ y.card)
    (hf : ∃ full, feasible required y p full)
    (ha : m ⊆ allowed edges required y p) (hm : isMatching m) :
    ∃ full, feasible required y p full ∧ ∀ s ∈ m, displays full s := by
  classical
  obtain ⟨w,hw⟩ := hf
  have hi (s) (h : s ∈ m) : (∀ t ∈ required, compatible s t) ∧ projectionValid y p s :=
    (mem_filter.mp (ha h)).2
  have hc : compatibleFamily (required ∪ m) := by
    intro u hu v hv
    rcases mem_union.mp hu with h|h <;> rcases mem_union.mp hv with h'|h'
    · exact display_comp hw.1.1 (hw.2.1 _ h) (hw.2.1 _ h')
    · exact comp_sym ((hi _ h').1 _ h)
    · exact (hi _ h).1 _ h'
    by_cases he : u = v
    · rw [he]; exact comp_refl _
    exact Or.inl (hm.2 _ h _ h' he)
  have hs : ∀ s ∈ required ∪ m, nontrivial s := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · exact display_nt hw.1 (hw.2.1 _ h)
    simp only [nontrivial,card_opposite,hm.1 _ h]
    omega
  have hv : ∀ s ∈ required ∪ m, projectionValid y p s := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · exact projection_of_displays hw.2.2 (hw.2.1 _ h)
    exact (hi _ h).2
  obtain ⟨t,ht,he,hr⟩ := extend_feasible hy hw hc hs hv
  exact ⟨_,⟨ht,fun s h => he _ (mem_union_left _ h),hr⟩, fun s h => he _ (mem_union_right _ h)⟩

/-- `thm:matching` A maximizing matching realizes the constrained doubleton minimum. -/
theorem exact_matching_bound {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ)
    (edges required : Finset (Finset X))
    (y : Finset X) («partial» : Finset (Finset ↥y))
    (hx : 5 ≤ Fintype.card X) (hy : 3 ≤ y.card)
    (hedge : ∀ p ∈ edges, p.card = 2 ∧ 0 < weight p)
    (hfeasible : ∃ full, feasible required y «partial» full) :
    ∃ matching full,
      matching ⊆ allowed edges required y «partial» ∧ isMatching matching ∧
      (∀ m, m ⊆ allowed edges required y «partial» → isMatching m →
        weightOf weight m ≤ weightOf weight matching) ∧
      feasible required y «partial» full ∧
      (∀ p ∈ matching, displays full p) ∧
      doubletonCost weight edges full = 2 * weightOf weight edges - weightOf weight matching ∧
      ∀ candidate, feasible required y «partial» candidate →
        doubletonCost weight edges full ≤ doubletonCost weight edges candidate := by

  classical
  let legal := allowed edges required y «partial»
  let choices := legal.powerset.filter isMatching
  have h0 : ∅ ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [isMatching]⟩
  obtain ⟨m,hm,hbest⟩ := exists_max_image _ (weightOf weight) ⟨_,h0⟩
  obtain ⟨hs,hmatch⟩ := mem_filter.mp hm
  have hsub := mem_powerset.mp hs
  obtain ⟨full,hf,hd⟩ := matching_extension edges required m y «partial» hx hy hfeasible hsub hmatch
  have hle (t) (ht : feasible required y «partial» t) :
      cherryWeight weight edges t ≤ weightOf weight m := by
    obtain ⟨ha,hb⟩ := feasible_matching hx (edges := edges) (fun s h => (hedge s h).1) ht
    exact hbest _ (mem_filter.mpr ⟨mem_powerset.mpr ha,hb⟩)
  have he : cherryWeight weight edges full = weightOf weight m := by
    refine le_antisymm (hle _ hf) ?_
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp (hsub hu)).1,hd u hu⟩)
      (fun u hu _ => (hedge _ (mem_filter.mp hu).1).2.le)
  refine ⟨m,full,hsub,hmatch,?_,hf,hd,?_,?_⟩
  · exact fun u hu hm => hbest u (mem_filter.mpr ⟨mem_powerset.mpr hu,hm⟩)
  · rw [doubletonCost,he]
  intro candidate h
  rw [doubletonCost,he,doubletonCost]
  exact sub_le_sub_left (hle _ h) _

end ParsimonyMatchingProof
