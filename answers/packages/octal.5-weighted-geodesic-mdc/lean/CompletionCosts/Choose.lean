module
public import CompletionCosts.Basic

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

theorem upperClade {α : Type*} [DecidableEq α] {g : Tree α} {A B : Finset α}
    (ha : A ∈ clusters g) (sub : A ⊆ B) :
    ∃ D ∈ clusters g, A ⊆ D ∧ D ⊆ B ∧
      ∀ E ∈ clusters g, D ⊆ E → E ⊆ B → E = D := by
  let F := (clusters g).filter fun E => A ⊆ E ∧ E ⊆ B
  have ne : F.Nonempty := ⟨A, mem_filter.mpr ⟨ha, Subset.rfl, sub⟩⟩
  obtain ⟨D, hd, hmax⟩ := F.exists_max_image Finset.card ne
  obtain ⟨cl, l, r⟩ := mem_filter.mp hd
  exact ⟨D, cl, l, r, fun E he de eb =>
    (eq_of_subset_of_card_le de (hmax E (mem_filter.mpr ⟨he, l.trans de, eb⟩))).symm⟩

theorem insertionChoice {α : Type*} [DecidableEq α] (S g : Tree α) (x : α)
    (species : (leafList S).Nodup) (sub : labels g ⊆ labels S) (hx : x ∈ labels S) :
    ∃ A ∈ clusters g, ∀ C ∈ clusters S,
      (x ∈ C → (C ∩ labels g).Nonempty → A ⊆ C) ∧
      (x ∉ C → ∀ D ∈ clusters g, D ⊆ C → ¬ A ⊂ D) := by
  let F := (clusters S).filter fun B => x ∈ B ∧ (B ∩ labels g).Nonempty
  obtain ⟨y, hy⟩ := labels_nonempty g
  have ne : F.Nonempty := ⟨labels S, mem_filter.mpr
    ⟨root_clade S, hx, y, mem_inter.mpr ⟨sub hy, hy⟩⟩⟩
  obtain ⟨B, hb, hmin⟩ := F.exists_min_image Finset.card ne
  obtain ⟨cb, xb, z, hz⟩ := mem_filter.mp hb
  obtain ⟨zb, zg⟩ := mem_inter.mp hz
  obtain ⟨A, ha, _, ab, maximal⟩ := upperClade (singleton_clade zg) (singleton_subset_iff.mpr zb)
  refine ⟨A, ha, ?_⟩
  intro C hc
  constructor
  · intro xc obs
    rcases laminar species cb hc ⟨x, mem_inter.mpr ⟨xb, xc⟩⟩ with bc | bc
    · exact ab.trans bc
    · exact ab.trans (eq_of_subset_of_card_le bc (hmin C (mem_filter.mpr ⟨hc, xc, obs⟩))).ge
  · intro xc D hd dc ad
    obtain ⟨v, hv⟩ := cluster_nonempty ha
    have hit : (C ∩ B).Nonempty := ⟨v, mem_inter.mpr ⟨dc (ad.1 hv), ab hv⟩⟩
    have incl := (laminar species hc cb hit).resolve_right (fun h => xc (h xb))
    exact ad.2 (maximal D hd ad.1 (dc.trans incl)).le

end CompletionCosts
