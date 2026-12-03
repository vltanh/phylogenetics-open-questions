module

public import QuotaConsensus.Core

@[expose] public section

namespace QuotaConsensus
open Finset
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {P : ι → System α} {w : ι → ℚ}

theorem complete_contains (F : System α) : F ⊆ complete F := by
  intro a ha
  exact Finset.mem_union_left _ ha

theorem complete_closed (F : System α) (a : SP α)
    (ha : a ∈ complete F) (hne : a.2 ≠ ∅) : stem a ∈ complete F := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, hne⟩, rfl⟩)
  · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
    have hzero : a.2 = ∅ := by rw [← hba]; rfl
    exact (hne hzero).elim

theorem complete_minimal (F G : System α) (hG : Compatible G) (hFG : F ⊆ G) :
    complete F ⊆ G := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hFG ha
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hb' := Finset.mem_filter.mp hb
    exact hG.stems b (hFG hb'.1) hb'.2

theorem completion_compatible (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Compatible (complete (consensus P w p q)) := by
  let F := consensus P w p q
  have hhalf : ∀ a ∈ F, (1 : ℚ) / 2 < support P w a := by
    intro a ha
    have hx := (mem_consensus p q a).mp ha
    linarith [quota_half hp hq a]
  have hthird : ∀ a ∈ F, a.2 ≠ ∅ → (2 : ℚ) / 3 < support P w a := by
    intro a ha hne
    have hx := (mem_consensus p q a).mp ha
    simp only [quota, hne, if_false] at hx
    linarith
  apply compatible_of_margins hw hP
  · apply complete_contains F
    rw [mem_consensus, support_unanimous hw _ (fun i => (hP i).root)]
    simpa [quota] using hp1
  · intro x
    apply complete_contains F
    rw [mem_consensus, support_unanimous hw _ (fun i => (hP i).tips x)]
    simpa [quota] using hp1
  · exact complete_closed F
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hhalf a ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hm := support_mono hw b (stem b) (fun i hi => (hP i).stems b hi hb'.2)
      linarith [hhalf b hb'.1]
  · intro a ha hne
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hthird a ha hne
    · obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
      have hzero : a.2 = ∅ := by rw [← hba]; rfl
      exact (hne hzero).elim

theorem prune_subset (F : System α) : prune F ⊆ F := by
  intro a ha
  exact (Finset.mem_filter.mp ha).1

theorem prune_closed (F : System α) (a : SP α)
    (ha : a ∈ prune F) (hne : a.2 ≠ ∅) : stem a ∈ prune F := by
  have ha' := Finset.mem_filter.mp ha
  have hs : stem a ∈ F := ha'.2.resolve_left hne
  exact Finset.mem_filter.mpr ⟨hs, Or.inl rfl⟩

theorem prune_maximal (F G : System α) (hG : Compatible G) (hGF : G ⊆ F) :
    G ⊆ prune F := by
  intro a ha
  apply Finset.mem_filter.mpr
  refine ⟨hGF ha, ?_⟩
  by_cases he : a.2 = ∅
  · exact Or.inl he
  · exact Or.inr (hGF (hG.stems a ha he))

theorem pruning_compatible (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Compatible (prune (consensus P w p q)) := by
  let F := consensus P w p q
  apply compatible_of_margins hw hP
  · apply Finset.mem_filter.mpr
    refine ⟨?_, Or.inl rfl⟩
    rw [mem_consensus, support_unanimous hw _ (fun i => (hP i).root)]
    simpa [quota] using hp1
  · intro x
    apply Finset.mem_filter.mpr
    refine ⟨?_, Or.inl rfl⟩
    rw [mem_consensus, support_unanimous hw _ (fun i => (hP i).tips x)]
    simpa [quota] using hp1
  · exact prune_closed F
  · intro a ha
    have hx := (mem_consensus p q a).mp (prune_subset F ha)
    linarith [quota_half hp hq a]
  · intro a ha hne
    have hx := (mem_consensus p q a).mp (prune_subset F ha)
    simp only [quota, hne, if_false] at hx
    linarith

/-- The two repairs are canonical in the inclusion order, not only locally minimal. -/
theorem canonical_repairs (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    let F := consensus P w p q
    Compatible (complete F) ∧ Compatible (prune F) ∧
    F ⊆ complete F ∧ prune F ⊆ F ∧
    (∀ G, Compatible G → F ⊆ G → complete F ⊆ G) ∧
    (∀ G, Compatible G → G ⊆ F → G ⊆ prune F) := by
  dsimp only
  exact ⟨completion_compatible hw hP hp hq hp1 hq1,
    pruning_compatible hw hP hp hq hp1 hq1, complete_contains _, prune_subset _,
    fun G hG hFG => complete_minimal _ G hG hFG,
    fun G hG hGF => prune_maximal _ G hG hGF⟩

end QuotaConsensus
