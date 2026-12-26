module

public import ParsimonyMatching.Completion

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s t u : Finset X} {f g : Finset (Finset X)}

variable {y : Finset X} {r : ↥y} {b : Finset ↥y}

omit [Fintype X] in
lemma nested_lift (b : Finset ↥y) (f : Finset (Finset X))
    (hf : ∀ s ∈ f, ∀ t ∈ f, nested s t)
    (hb : ∀ t ∈ f, nested b (projected y t)) :
    ∃ a, projected y a = b ∧ ∀ t ∈ f, nested a t := by
  classical
  let d := f.filter fun u => (projected y u).Nonempty ∧ projected y u ⊆ b
  let a := b.image Subtype.val ∪ d.biUnion id
  have hp : projected y a = b := by
    ext x; rw [mem_proj, mem_union]
    constructor
    · rintro (h|h)
      · obtain ⟨z,hz,hzx⟩ := mem_image.mp h
        exact Subtype.ext hzx ▸ hz
      obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hu).2.2 (mem_proj.mpr hxu)
    exact fun hx => Or.inl (mem_image_of_mem _ hx)
  refine ⟨a,hp,?_⟩
  intro t ht
  have hinc (u) (hu : u ∈ d) : u ⊆ a := fun x hx =>
    mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨u,hu,hx⟩))
  by_cases he : t ⊆ a
  · exact Or.inr (Or.inl he)
  by_cases hdis : Disjoint t a
  · exact Or.inr (Or.inr hdis.symm)
  have hw : ¬(projected y t).Nonempty ∨ ¬projected y t ⊆ b :=
    not_and_or.mp fun h => he (hinc t (mem_filter.mpr ⟨ht,h⟩))
  have hu (u) (hd : u ∈ d) : u ⊆ t ∨ Disjoint t u := by
    rcases hf _ ht _ (mem_filter.mp hd).1 with h|h|h
    · exact False.elim (he (h.trans (hinc u hd)))
    · exact Or.inl h
    exact Or.inr h
  obtain ⟨x,htx,hax⟩ := not_disjoint_iff.mp hdis
  have hmee : ¬Disjoint b (projected y t) := by
    intro h
    rcases mem_union.mp hax with hm|hm
    · obtain ⟨v,hv,hvx⟩ := mem_image.mp hm
      exact disjoint_left.mp h hv (mem_proj.mpr (hvx.symm ▸ htx))
    obtain ⟨u,hud,hxu⟩ := mem_biUnion.mp hm
    have hut := (hu u hud).resolve_right fun h' => disjoint_left.mp h' htx hxu
    obtain ⟨v,hv⟩ := (mem_filter.mp hud).2.1
    exact disjoint_left.mp h ((mem_filter.mp hud).2.2 hv) (proj_mono y hut hv)
  have hn : (projected y t).Nonempty := by
    obtain ⟨v,_,hv⟩ := not_disjoint_iff.mp hmee
    exact ⟨v,hv⟩
  have hbt : b ⊆ projected y t :=
    (hb t ht).resolve_right fun h => hmee (h.resolve_left (hw.resolve_left (not_not.mpr hn)))
  left
  intro z hz
  rcases mem_union.mp hz with hm|hm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact mem_proj.mp (hbt hv)
  obtain ⟨u,hud,hzu⟩ := mem_biUnion.mp hm
  rcases hu u hud with hut|hut
  · exact hut hzu
  obtain ⟨v,hv⟩ := (mem_filter.mp hud).2.1
  exact False.elim (disjoint_left.mp (proj_disjoint y hut) (hbt ((mem_filter.mp hud).2.2 hv)) hv)

lemma lift_one (r : ↥y) (hc : compatibleFamily f) (hb : nontrivial b)
    (hcomp : ∀ t ∈ f, compatible b (projected y t)) :
    ∃ a, nontrivial a ∧ sameSplit (projected y a) b ∧ ∀ t ∈ f, compatible a t := by
  have hn : ∀ s ∈ f.image (side r.val), ∀ t ∈ f.image (side r.val), nested s t := by
    intro s hs t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact (nested_iff _).mp (hc _ hu _ hv)
  have hp (s) (hs : s ∈ f.image (side r.val)) : nested (side r b) (projected y s) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    rw [side_proj]
    exact (nested_iff r).mp (hcomp _ hu)
  obtain ⟨a,ha,h⟩ := nested_lift _ _ hn hp
  have hsame := same_swap (side_same r b)
  rw [← ha] at hsame
  refine ⟨a,proj_nt ((same_nontriv hsame).mpr hb),hsame,?_⟩
  have hr : r.val ∉ a := fun hz => no_root r (s := b) (ha ▸ mem_proj.mpr hz)
  intro s hs; rw [nested_iff r.val,side,ite_eq_right hr]
  exact h _ (mem_image_of_mem _ hs)

omit [Fintype X] [DecidableEq X] in
lemma card_y (hy : 3 ≤ y.card) : 3 ≤ Fintype.card (↥y) := by simpa

omit [DecidableEq X] in
lemma card_x (hy : 3 ≤ y.card) : 3 ≤ Fintype.card X := hy.trans (card_le_univ _)

lemma restriction_rigid (r : ↥y) (hy : 3 ≤ y.card) (hf : binarySystem f)
    (h : ∀ s ∈ f, compatible b (projected y s)) (hb : nontrivial b) :
    ∃ s ∈ f, sameSplit (projected y s) b := by
  obtain ⟨a,ha,hb',hc⟩ := lift_one r hf.1 hb h
  obtain ⟨s,hs,hs'⟩ := binary_maximal r.val (card_x hy) hf ha hc
  exact ⟨s,hs,same_trans (same_swap (proj_same y hs')) hb'⟩

lemma projected_binary (r : ↥y) (hy : 3 ≤ y.card) (hf : binarySystem f) :
    ∃ p : Finset (Finset ↥y), binarySystem p ∧ displaysRestriction y p f := by
  classical
  let z := (f.image (projected y)).filter nontrivial
  have hz : compatibleFamily z := by
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    exact proj_comp _ (hf.1 _ ha _ hb)
  obtain ⟨p,hp,he⟩ := binary_completion z (card_y hy) hz (fun _ h => (mem_filter.mp h).2)
  refine ⟨p,hp,?_⟩
  intro u hu
  constructor
  · intro h
    refine restriction_rigid r hy hf ?_ hu
    intro s hs
    by_cases hs' : nontrivial (projected y s)
    · exact display_comp hp.1 h (he _ (mem_filter.mpr ⟨mem_image_of_mem _ hs,hs'⟩))
    exact comp_sym (trivial_comp hs' u)
  rintro ⟨s,hs,h⟩
  exact display_same (same_swap h) (he _ (mem_filter.mpr
    ⟨mem_image_of_mem _ hs,(same_nontriv h).mpr hu⟩))

end ParsimonyMatchingProof
