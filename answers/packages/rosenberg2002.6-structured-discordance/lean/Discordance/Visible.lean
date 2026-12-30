module

public import Discordance.Recover
public import Discordance.History

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {I K J Y : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

lemma spectrum_point (x : I → J → ℝ) (f : Finset I → ℝ)
    (hx : Function.Injective (node x)) (S : Finset I) :
    spectrum x f (node x S) = contrast f S := by
  simp [spectrum, hx.eq_iff]

omit [DecidableEq I] in
lemma nodes_iff {x : I → J → ℝ} {u : J → ℝ} :
    u ∈ nodes x ↔ ∃ S, node x S = u :=
  ⟨node_of_mem, fun ⟨_, h⟩ => h ▸ node_mem _ _⟩

omit [DecidableEq I] in
lemma node_full_iff (x : I → J → ℝ) :
    (nodes x).card = 2 ^ Fintype.card I ↔ Function.Injective (node x) := by
  unfold nodes
  rw [← Fintype.card_finset, ← card_univ, card_image_iff, coe_univ, Set.injOn_univ]

lemma complete_nodes (x : I → J → ℝ) (y : K → J → ℝ)
    (f : Y → Finset I → ℝ) (g : Y → Finset K → ℝ)
    (hx : Function.Injective (node x)) (hc : Fintype.card K ≤ Fintype.card I)
    (hv : ∀ S : Finset I, S ≠ ∅ → ∃ z, contrast (f z) S ≠ 0)
    (hs : ∀ z, spectrum x (f z) = spectrum y (g z)) :
    nodes x = nodes y ∧ Function.Injective (node y) := by
  have hsub : nodes x ⊆ nodes y := by
    intro u hu
    obtain ⟨S, rfl⟩ := node_of_mem hu
    by_cases h : S = ∅
    · rw [h, show node x ∅ = 1 by ext; simp [node]]
      exact one_node _
    obtain ⟨z, hz⟩ := hv _ h
    by_contra hne
    rw [← spectrum_point x _ hx S, hs, spectrum_away _ _ hne] at hz
    exact hz rfl
  have h₀ := (node_full_iff x).mpr hx
  have h₁ := (node_card y).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
  have he := eq_of_subset_of_card_le hsub (h₁.trans h₀.ge)
  exact ⟨he, (node_full_iff y).mp (le_antisymm (node_card y) (by
    rw [← he, h₀]
    exact Nat.pow_le_pow_right (by decide) hc))⟩

omit [DecidableEq I] [DecidableEq K] in
lemma cost_sets (a : I → J → ℝ) (b : K → J → ℝ)
    (he : nodes (survival a) = nodes (survival b)) :
    Set.range (integratedCost a) = Set.range (integratedCost b) := by
  ext u
  have hx := Finset.ext_iff.mp he (fun j => Real.exp (-u j))
  simpa only [nodes_iff, equal_cost_iff, Set.mem_range] using hx

omit [Fintype I] [Fintype K] [DecidableEq I] in
lemma relabel_costs (a : I → J → ℝ) (b : K → J → ℝ) (e : I ≃ K)
    (he : ∀ i, a i = b (e i)) (S : Finset I) :
    node (survival a) S = node (survival b) (S.image e) := by
  rw [node_cost, node_cost]
  funext j
  unfold integratedCost
  rw [sum_image e.injective.injOn]
  simp_rw [he]

omit [Fintype I] [Fintype K] in
lemma relabel_response (f : Finset I → ℝ) (g : Finset K → ℝ) (e : I ≃ K)
    (hc : ∀ S, contrast f S = contrast g (S.image e)) (B : Finset I) :
    f B = g (B.image e) := by
  rw [← recover_response f B, ← recover_response g (B.image e)]
  unfold subsetSum
  refine sum_bij' (fun S _ => S.image e) (fun T _ => T.image e.symm) ?_ ?_ ?_ ?_ ?_
  · intro S h
    exact mem_powerset.mpr (image_subset_image (mem_powerset.mp h))
  · intro T h
    have hs := image_subset_image (f := e.symm) (mem_powerset.mp h)
    simpa [image_image, Function.comp_def] using mem_powerset.mpr hs
  · intro S _
    simp [image_image, Function.comp_def]
  · intro T _
    simp [image_image, Function.comp_def]
  · exact fun S _ => hc S

/-- `thm:visible` Full visibility determines all exposures and conditional reports up to relabelling. -/
theorem visible_identification [Fintype J] (a : I → J → ℝ) (b : K → J → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ k j, 0 ≤ b k j)
    (f : Y → Finset I → ℝ) (g : Y → Finset K → ℝ)
    (hx : Function.Injective (node (survival a))) (hc : Fintype.card K ≤ Fintype.card I)
    (hv : ∀ S : Finset I, S ≠ ∅ → ∃ z, contrast (f z) S ≠ 0)
    (hm : ∀ z, observation (survival a) (f z) = observation (survival b) (g z)) :
    ∃ e : I ≃ K, (∀ i, a i = b (e i)) ∧ ∀ z B, f z B = g z (B.image e) := by
  have hs (z) := (panel_match _ _ _ _).mp (hm z)
  obtain ⟨he, hy⟩ := complete_nodes _ _ f g hx hc hv hs
  obtain ⟨e, heq⟩ := recover_costs a b (distinct_cost hx) (distinct_cost hy)
    ha hb (cost_sets a b he)
  refine ⟨e, heq, fun z => relabel_response _ _ e (fun S => ?_)⟩
  rw [← spectrum_point _ _ hx S, hs, relabel_costs a b e heq, spectrum_point _ _ hy]

end Discordance.Proof
