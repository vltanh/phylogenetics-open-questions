module

public import ParsimonyMatching.Lift

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s t u : Finset X} {f g : Finset (Finset X)}

variable {y : Finset X} {p : Finset (Finset ↥y)}

lemma projection_of_displays (hr : displaysRestriction y p f) (hd : displays f s) :
    projectionValid y p s := by
  intro h
  obtain ⟨t,ht,hc⟩ := hd
  exact (hr _ h).mpr ⟨_,ht,same_swap (proj_same _ hc)⟩

omit [Fintype X] in
lemma projection_transfer {q : Finset (Finset ↥y)} (hp : displaysRestriction y p f)
    (hq : displaysRestriction y q f) (hs : projectionValid y p s) :
    projectionValid y q s :=
  fun h => (hq _ h).mpr ((hp _ h).mp (hs h))

omit [Fintype X] in
lemma projection_compatible (hp : binarySystem p) (s : Finset X) (hs : projectionValid y p s)
    (b : Finset ↥y) (hb : b ∈ p) : compatible b (projected y s) := by
  by_cases h : nontrivial (projected y s)
  · exact display_comp hp.1 (display_mem hb) (hs h)
  exact comp_sym (trivial_comp h _)

lemma lift_all (r : ↥y) (hp : binarySystem p) (hc : compatibleFamily f)
    (hs : ∀ s ∈ f, nontrivial s) (hv : ∀ s ∈ f, projectionValid y p s) :
    ∃ g, f ⊆ g ∧ compatibleFamily g ∧ (∀ t ∈ g, nontrivial t) ∧
      (∀ b ∈ p, ∃ a ∈ g, sameSplit (projected y a) b) := by
  classical
  let z := (univ : Finset (Finset (Finset X))).filter (fun g =>
    f ⊆ g ∧ compatibleFamily g ∧ (∀ s ∈ g, nontrivial s) ∧ (∀ s ∈ g, projectionValid y p s))
  have hf : f ∈ z := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hc,hs,hv⟩
  obtain ⟨g,hg,hmax⟩ := exists_max_image _ card ⟨_,hf⟩
  obtain ⟨hfg,hc',hs',hv'⟩ := (mem_filter.mp hg).2
  refine ⟨g,hfg,hc',hs',?_⟩
  intro b hb
  obtain ⟨a,ha,heq,hcomp⟩ := lift_one r hc' (hp.2.1 _ hb)
    (fun t ht => projection_compatible hp _ (hv' _ ht) _ hb)
  refine ⟨a,?_,heq⟩
  have hm : insert a g ∈ z := by
    refine mem_filter.mpr ⟨mem_univ _,hfg.trans (subset_insert ..),?_,?_,?_⟩
    · intro u hu v hw
      rcases mem_insert.mp hu with h|h <;> rcases mem_insert.mp hw with h'|h'
      · rw [h,h']; exact comp_refl _
      · rw [h]; exact hcomp _ h'
      · rw [h']; exact comp_sym (hcomp _ h)
      exact hc' _ h _ h'
    · intro s hs
      rcases mem_insert.mp hs with rfl|h
      · exact ha
      exact hs' _ h
    intro s hs
    rcases mem_insert.mp hs with rfl|h
    · exact fun _ => display_same heq (display_mem hb)
    exact hv' _ h
  by_contra h
  have hi := hmax _ hm
  rw [card_insert_of_notMem h] at hi
  omega

/-- `lem:lift` Projection criterion for simultaneous realization. -/
theorem split_lift {X : Type} [Fintype X] [DecidableEq X]
    (required : Finset (Finset X)) (y : Finset X)
    («partial» : Finset (Finset ↥y)) (hy : 3 ≤ y.card)
    (hp : binarySystem «partial») (hc : compatibleFamily required)
    (hs : ∀ s ∈ required, nontrivial s) :
    (∃ full, feasible required y «partial» full) ↔
      (∀ s ∈ required, projectionValid y «partial» s) := by

  constructor
  · rintro ⟨full,_,he,hr⟩ s hs
    exact projection_of_displays hr (he _ hs)
  intro hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < y.card by omega)
  let r : ↥y := ⟨x,hx⟩
  obtain ⟨g,hg,hc',hs',hl⟩ := lift_all r hp hc hs hv
  obtain ⟨full,hf,he⟩ := binary_completion g (card_x hy) hc' hs'
  refine ⟨full,hf,fun s h => he _ (hg h),?_⟩
  have hback (b) (hb : b ∈ «partial») : ∃ u ∈ full, sameSplit (projected y u) b := by
    obtain ⟨a,ha,ha'⟩ := hl _ hb
    obtain ⟨u,hu,hu'⟩ := he a ha
    exact ⟨_,hu,same_trans (same_swap (proj_same y hu')) ha'⟩
  intro b hb
  constructor
  · rintro ⟨t,ht,ht'⟩
    obtain ⟨u,hu,hu'⟩ := hback _ ht
    exact ⟨_,hu,same_trans hu' (same_swap ht')⟩
  rintro ⟨u,hu,hu'⟩
  refine binary_maximal r (card_y hy) hp hb ?_
  intro t ht
  obtain ⟨v,hv,hv'⟩ := hback _ ht
  exact (same_comp hu').mp (comp_sym ((same_comp hv').mp
    (proj_comp _ (hf.1 _ hv _ hu))))

lemma extend_feasible {required : Finset (Finset X)} (hy : 3 ≤ y.card)
    (hf : feasible required y p f) (hc : compatibleFamily g)
    (hs : ∀ s ∈ g, nontrivial s) (hv : ∀ s ∈ g, projectionValid y p s) :
    ∃ full, feasible g y p full := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < y.card by omega)
  obtain ⟨q,hq,hr⟩ := projected_binary (y := y) ⟨x,hx⟩ hy hf.1
  obtain ⟨full,hb,he,hr'⟩ := (split_lift g y q hy hq hc hs).mpr
    (fun s h => projection_transfer hf.2.2 hr (hv _ h))
  exact ⟨_,hb,he,fun b h => (hf.2.2 _ h).trans ((hr _ h).symm.trans (hr' _ h))⟩

end ParsimonyMatchingProof
