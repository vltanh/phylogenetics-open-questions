import GoodForest.LeafCriterion

namespace GoodForest
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S B : Finset V}

theorem internal_subset_iff {T : SimpleGraph V} :
    internal S T ⊆ B ↔ ∀ v ∈ S \ B, Leaf T v := by
  classical
  constructor
  · intro h v hv
    obtain ⟨hvS, hvB⟩ := Finset.mem_sdiff.mp hv
    by_contra hn
    exact hvB (h (by simpa [internal] using And.intro hvS hn))
  · intro h v hv
    obtain ⟨hvS, hvL⟩ := Finset.mem_filter.mp hv
    by_contra hn
    exact hvL (h v (Finset.mem_sdiff.mpr ⟨hvS, hn⟩))

theorem core_eq_deleted :
    {v : V | v ∉ (S : Set V) ∨ v ∈ (B : Set V)} = ((S \ B : Finset V) : Set V)ᶜ := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff]
  tauto

theorem connector_criterion (hG : G.Connected) (hi : Independent G (S : Set V))
    (hr : ∃ r : V, r ∉ S) :
    (Core G (S : Set V) (B : Set V)).Connected ↔
      ∃ T, SpanningTree G T ∧ internal S T ⊆ B := by
  classical
  have hL : Independent G ((S \ B : Finset V) : Set V) := by
    intro u hu v hv
    exact hi (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1
  have hne : (((S \ B : Finset V) : Set V)ᶜ).Nonempty := by
    obtain ⟨r, hr⟩ := hr
    exact ⟨r, fun h => hr (Finset.mem_sdiff.mp h).1⟩
  have hc := leaf_criterion hG hL hne
  have hcore := congrArg (fun s : Set V => (G.induce s).Connected) (core_eq_deleted (S := S) (B := B))
  change (G.induce {v : V | v ∉ (S : Set V) ∨ v ∈ (B : Set V)}).Connected ↔ _
  rw [hcore, ← hc]
  simp only [leafCapable, internal_subset_iff, Finset.mem_coe]

theorem budget_equivalence (hG : G.Connected) (hi : Independent G (S : Set V))
    (hr : ∃ r : V, r ∉ S) (k : ℕ) :
    (∃ T, SpanningTree G T ∧ (internal S T).card ≤ k) ↔
      ∃ B : Finset V, B ⊆ S ∧ B.card ≤ k ∧
        (Core G (S : Set V) (B : Set V)).Connected := by
  classical
  constructor
  · rintro ⟨T, hT, hk⟩
    refine ⟨internal S T, Finset.filter_subset _ _, hk, ?_⟩
    exact (connector_criterion hG hi hr).mpr ⟨T, hT, Finset.Subset.refl _⟩
  · rintro ⟨B, _, hk, hB⟩
    obtain ⟨T, hT, hTB⟩ := (connector_criterion hG hi hr).mp hB
    exact ⟨T, hT, (Finset.card_le_card hTB).trans hk⟩

theorem weighted_budget_equivalence (hG : G.Connected)
    (hi : Independent G (S : Set V)) (hr : ∃ r : V, r ∉ S)
    (w : V → ℕ) (k : ℕ) :
    (∃ T, SpanningTree G T ∧ (∑ v ∈ internal S T, w v) ≤ k) ↔
      ∃ B : Finset V, B ⊆ S ∧ (∑ v ∈ B, w v) ≤ k ∧
        (Core G (S : Set V) (B : Set V)).Connected := by
  classical
  constructor
  · rintro ⟨T, hT, hk⟩
    refine ⟨internal S T, Finset.filter_subset _ _, hk, ?_⟩
    exact (connector_criterion hG hi hr).mpr ⟨T, hT, Finset.Subset.refl _⟩
  · rintro ⟨B, _, hk, hB⟩
    obtain ⟨T, hT, hTB⟩ := (connector_criterion hG hi hr).mp hB
    exact ⟨T, hT, (Finset.sum_le_sum_of_subset_of_nonneg hTB
      (fun _ _ _ => Nat.zero_le _)).trans hk⟩

end GoodForest
