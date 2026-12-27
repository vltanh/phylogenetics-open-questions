module

public import OrdinalLCA.Counts

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

variable {n h g : ℕ} {width : Fin h → ℕ}

private abbrev Basic (width : Fin h → ℕ) := Option (Σ i : Fin h, Fin (width i))

private def tag : Leaf width g → Basic width ⊕ Fin g
  | .focus => .inl none
  | .marker i j => .inl (some ⟨i, j⟩)
  | .extra j => .inr j

private lemma tag_injective : Function.Injective (tag (width := width) (g := g)) := by
  rintro (x | ⟨i, j⟩ | t) (y | ⟨k, l⟩ | u) he <;> simp_all [tag]

private lemma attach (V : Finset (Fin n)) (base : Basic width → Fin n)
    (hi : Function.Injective base) (hm : ∀ u, base u ∈ V)
    (hc : V.card = (∑ i, width i) + 1 + g) :
    ∃ label : Leaf width g ↪ Fin n, (∀ v, v ∈ V ↔ ∃ a, label a = v) ∧
      label .focus = base none ∧ ∀ i j, label (.marker i j) = base (some ⟨i, j⟩) := by
  let used := univ.image base
  let free := V \ used
  have hsub : used ⊆ V := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact hm u
  have hcard : Fintype.card (Fin g) = Fintype.card ↥free := by
    rw [Fintype.card_fin, Fintype.card_coe, card_sdiff_of_subset hsub,
      card_image_of_injective _ hi, card_univ, hc]
    simp [Basic, Fintype.card_sigma]
  let e := Fintype.equivOfCardEq hcard
  let code : Basic width ⊕ Fin g → Fin n := Sum.elim base (fun j => (e j).val)
  have hne (a : Basic width) (j : Fin g) : base a ≠ (e j).val := by
    intro he
    exact (mem_sdiff.mp (e j).property).2 (he ▸ mem_image_of_mem base (mem_univ _))
  have hinj : Function.Injective code := by
    rintro (a | a) (b | b) he
    · exact congrArg _ (hi he)
    · exact False.elim (hne a b he)
    · exact False.elim (hne b a he.symm)
    · exact congrArg _ (e.injective (Subtype.ext he))
  let label : Leaf width g ↪ Fin n := ⟨code ∘ tag, hinj.comp tag_injective⟩
  refine ⟨label, ?_, rfl, fun _ _ => rfl⟩
  intro v
  constructor
  · intro hv
    by_cases hu : v ∈ used
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hu
      cases a with
      | none => exact ⟨.focus, rfl⟩
      | some p => exact ⟨.marker p.1 p.2, rfl⟩
    · have hf : v ∈ free := mem_sdiff.mpr ⟨hv, hu⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨v, hf⟩
      exact ⟨.extra j, congrArg Subtype.val hj⟩
  · rintro ⟨a, rfl⟩
    cases a with
    | focus => exact hm none
    | marker i j => exact hm (some ⟨i, j⟩)
    | extra j => exact (mem_sdiff.mp (e j).property).1

namespace Cell

private lemma old (i : Fin h) (s : ℕ) : i.val < h+s := by omega

private lemma slot (i : Fin h) (j : Fin (width i)) :
    j.val < extend width i.val := by simp

private def site (width : Fin h → ℕ) (s : ℕ) : Basic width → Node (extend width) (h+s)
  | none => finish _ _
  | some ⟨i, j⟩ => token (extend width) (old i s) (slot i j)

private lemma site_injective (width : Fin h → ℕ) (s : ℕ) :
    Function.Injective (site width s) := by
  have hlt (i : Fin h) (j : Fin (width i)) :
      (site width s (some ⟨i,j⟩)).val < (site width s none).val :=
    earlier (extend width) (old i s) (marker_tip (slot i j)).2.2.1
  rintro (_ | ⟨i, j⟩) (_ | ⟨l, t⟩) he
  · rfl
  · exact False.elim ((hlt l t).ne (congrArg Fin.val he.symm))
  · exact False.elim ((hlt i j).ne (congrArg Fin.val he))
  · have h := congrArg Fin.val he
    have hel := Fin.ext (unique_cell (extend width) (marker_tip (slot i j)).2.2.1
      (marker_tip (slot l t)).2.2.1 h)
    subst l
    have heq : j = t := by
      apply Fin.ext
      simpa [site, token, atCell, tip] using h
    subst t
    rfl

lemma labeled (hh : 0 < h) (hp : ∀ i, 0 < width i)
    (s : ℕ) (hs : guardBound width + s = g) :
    ∃ (label : Leaf width g ↪ Node (extend width) (h+s))
      (u : (i : Fin h) → Fin (width i) → Node (extend width) (h+s)),
      specified (graph (extend width) (h+s)) label u := by
  let W := extend width
  let E := graph W (h+s)
  let V := univ.filter fun v => outdegree E v = 0
  have hmem (a : Basic width) : site width s a ∈ V := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    cases a with
    | none => exact end_degree W (h+s)
    | some p => exact (private_edge (old p.1 s) (slot p.1 p.2)).2.2
  have hcard : V.card = (∑ i, width i) + 1 + g := by
    rw [← hs, ← add_assoc]
    exact leaf_count hh hp s
  obtain ⟨label, hv, hf, hm⟩ := attach V (site width s) (site_injective width s) hmem hcard
  refine ⟨label, fun i j => marker W (old i s) (slot i j), ?_, ?_, ?_, ?_⟩
  · exact fun v => by simpa [V, E, W] using hv v
  · intro i j
    rw [hf, hm]
    exact lca (extend_pos hp) (old i s) (slot i j)
  · intro i k j l hik
    exact compare (extend_pos hp) (old i s) (old k s) (slot i j) (slot k l) hik
  · intro i j l hne
    rw [hm]
    exact forbid (old i s) (slot i j) (slot i l) (fun h => hne (Fin.ext h))

end Cell
end OrdinalLCA
