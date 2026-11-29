module

public import ExchangeableClades.ModelDefs
public import ExchangeableClades.Histories

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExchangeableClades

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Token membership is equivalent to membership of a tagged leaf in the expanded clade. -/
theorem expand_tag_iff {desc : β → Block α} (hd : DisjointDescendants desc)
    {i : β} {a : α} (ha : a ∈ desc i) (B : Block β) :
    a ∈ expand desc B ↔ i ∈ B := by
  constructor
  · intro h
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp h
    by_cases hji : j = i
    · simpa [hji] using hj
    · exact False.elim (Finset.disjoint_left.mp (hd i j (fun he => hji he.symm)) ha haj)
  · intro hi
    exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩

theorem expand_injective {desc : β → Block α} (hd : DisjointDescendants desc)
    (hne : ∀ i, (desc i).Nonempty) : Function.Injective (expand desc) := by
  intro B C he
  ext i
  obtain ⟨a, ha⟩ := hne i
  rw [← expand_tag_iff hd ha B, ← expand_tag_iff hd ha C, he]

/-- Unequal descendant-block sizes have no effect on the tagged shared-clade count. -/
theorem sharedClades_expand {desc : β → Block α} (hd : DisjointDescendants desc)
    (hne : ∀ i, (desc i).Nonempty) (H : Forest β)
    {i j : β} {a b : α} (ha : a ∈ desc i) (hb : b ∈ desc j) :
    sharedClades (H.image (expand desc)) a b = sharedClades H i j := by
  have he : (H.image (expand desc)).filter (fun C => a ∈ C ∧ b ∈ C) =
      (H.filter (fun C => i ∈ C ∧ j ∈ C)).image (expand desc) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, haB, hbB⟩
      exact ⟨B, ⟨hB, (expand_tag_iff hd ha B).mp haB,
        (expand_tag_iff hd hb B).mp hbB⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hiB, hjB⟩, rfl⟩
      exact ⟨⟨B, hB, rfl⟩, (expand_tag_iff hd ha B).mpr hiB,
        (expand_tag_iff hd hb B).mpr hjB⟩
  unfold sharedClades
  rw [he, Finset.card_image_of_injective _ (expand_injective hd hne)]

/-- Before the cut, each existing clade lies inside a single active descendant block,
so it cannot contain tagged leaves from two distinct active lineages. -/
theorem preCut_shared_zero {desc : β → Block α} (hd : DisjointDescendants desc)
    (H : Forest α) (hH : ∀ C ∈ H, ∃ k, C ⊆ desc k)
    {i j : β} {a b : α} (hij : i ≠ j) (ha : a ∈ desc i) (hb : b ∈ desc j) :
    H.filter (fun C => a ∈ C ∧ b ∈ C) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨hCH, haC, hbC⟩ := Finset.mem_filter.mp hC
  obtain ⟨k, hCk⟩ := hH C hCH
  have hik : i = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (hd i k hne) ha (hCk haC)
  have hjk : j = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (hd j k hne) hb (hCk hbC)
  exact hij (hik.trans hjk.symm)

/-- The formal continuation reward is exactly the full leaf-genealogy clade count
for distinct active lineage tags, including all pre-cut subtrees. -/
theorem continuation_is_actual_clade_count [Fintype β] {r : ℕ}
    {s : Schedule β r} {h : History β r} (hh : Legal s h)
    {desc : β → Block α} (hd : DisjointDescendants desc)
    (hne : ∀ i, (desc i).Nonempty) (past : Forest α)
    (hpast : ∀ C ∈ past, ∃ k, C ⊆ desc k)
    {i j : β} {a b : α} (hij : i ≠ j) (ha : a ∈ desc i) (hb : b ∈ desc j) :
    eventScore h i j =
      (sharedClades (past ∪ (eventClades h).image (expand desc)) a b : ℝ) := by
  have hp := preCut_shared_zero hd past hpast hij ha hb
  have he := sharedClades_expand hd hne (eventClades h) ha hb
  rw [eventScore_eq_sharedClades hh]
  congr 1
  unfold sharedClades at he ⊢
  rw [Finset.filter_union, hp, Finset.empty_union]
  exact he.symm

theorem sharedClades_as_sum [Fintype α] (H : Forest α) (a b : α) :
    (sharedClades H a b : ℝ) =
      ∑ C : Block α, if C ∈ H ∧ a ∈ C ∧ b ∈ C then 1 else 0 := by
  rw [Finset.sum_boole]
  unfold sharedClades
  have he : H.filter (fun C => a ∈ C ∧ b ∈ C) =
      Finset.univ.filter (fun C => C ∈ H ∧ a ∈ C ∧ b ∈ C) := by
    ext C
    simp
  exact congrArg (fun F : Forest α => (F.card : ℝ)) he

/-- Clade marginals alone determine the expected shared-clade matrix. -/
theorem clade_marginals_determine_scores [Fintype α] {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (H : Ω → Forest α) (a b : α) :
    (∑ ω, p ω * (sharedClades (H ω) a b : ℝ)) =
      ∑ C : Block α, if a ∈ C ∧ b ∈ C then cladeProbability p H C else 0 := by
  simp_rw [sharedClades_as_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hc : a ∈ C ∧ b ∈ C
  · simp [hc, cladeProbability, mul_ite]
  · simp [hc]

end ExchangeableClades
