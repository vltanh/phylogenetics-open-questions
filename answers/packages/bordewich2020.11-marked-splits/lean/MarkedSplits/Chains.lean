module

public import MarkedSplits.ChainModel
public import MarkedSplits.Hull

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {T : Tips} {x y z u : ℕ} {i : Fin 4}

private theorem other_child {A : Finset Arc} {v a b c : V}
    (h : (post A v).card ≤ 2) (ha : (v,a) ∈ A) (hb : (v,b) ∈ A) (hc : (v,c) ∈ A)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  have hcard := card_erase_add_one (mem_post.mpr ha)
  exact card_le_one_iff.mp (show ((post A v).erase a).card ≤ 1 by omega)
    (mem_erase.mpr ⟨hba,mem_post.mpr hb⟩) (mem_erase.mpr ⟨hca,mem_post.mpr hc⟩)

theorem CherryFree.nonleaf (h : CherryFree T) (i : Fin 4)
    (hx : x ∈ T.X) (hy : y ∈ T.X) : T.p i x ≠ .inl y := by
  intro he
  have hp := h.parent i x hx
  rw [he] at hp
  exact h.sink i y hy _ hp

theorem CherryFree.unique_up (h : CherryFree T) (ha : nextTaxon T x z) (hb : nextTaxon T y z) :
    x = y := by
  apply h.free _ ha.1 _ hb.1
  intro i
  exact (h.rooted i).parent (ha.2.2 i) (hb.2.2 i)

theorem CherryFree.unique_down (h : CherryFree T) (ha : nextTaxon T x y)
    (hb : nextTaxon T x z) : y = z := by
  apply h.free _ ha.2.1 _ hb.2.1
  intro i
  exact other_child (h.binary i _) (h.parent i _ ha.1) (ha.2.2 i) (hb.2.2 i)
    (h.nonleaf i ha.2.1 ha.1) (h.nonleaf i hb.2.1 hb.1)

theorem strict_chain_paths {T : Tips} (h : CherryFree T) :
    (∀ x y z, nextTaxon T x z → nextTaxon T y z → x = y) ∧
    (∀ x y z, nextTaxon T x y → nextTaxon T x z → y = z) ∧
    (∃ t : ℕ → ℕ, ∀ x y, nextTaxon T x y → t x < t y) := by
  obtain ⟨t,ht⟩ := h.order 0
  exact ⟨fun _ _ _ => h.unique_up,fun _ _ _ => h.unique_down,t ∘ T.p 0,
    fun _ _ he => ht _ (he.2.2 0)⟩

private theorem over_cherry (h : CherryFree T) (ha : nextTaxon T x z)
    (hy : y ∈ T.X) (he : T.p i x = T.p i y) : x = y := by
  have hy' := h.parent i _ hy
  rw [← he] at hy'
  exact Sum.inl.inj (other_child (h.binary i _) (ha.2.2 i) (h.parent i _ ha.1) hy'
    (h.nonleaf i ha.2.1 ha.1).symm (h.nonleaf i ha.2.1 hy).symm)

theorem disjoint_parents {T : Tips} (h : CherryFree T) {x y : ℕ}
    (hx : onChain T x) (hy : onChain T y) (i : Fin 4) (he : T.p i x = T.p i y) : x = y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  rcases ha with ha|ha
  · exact over_cherry h ha (hb.elim (·.1) (·.2.1)) he
  rcases hb with hb|hb
  · exact (over_cherry h hb ha.2.1 he.symm).symm
  have he' : T.p i a = T.p i b := (h.rooted i).parent (ha.2.2 i) (he.symm ▸ hb.2.2 i)
  obtain rfl := over_cherry h ha hb.1 he'
  exact h.unique_down ha hb

theorem generator_sides (k internal edgeRetic leafRetic edges : ℕ)
    (hr : k = edgeRetic + leafRetic)
    (hi : edges = internal + 2*k)
    (ho : edges = 1 + 2*internal + edgeRetic) :
    edges + leafRetic + 1 ≤ 5*k := by omega

private theorem counts {D : SideData} (h : SideRules D) {R : Finset ℕ} (hr : removal D R) :
    R.card ≤ 2*D.sides.card := by
  have hl : (R.filter (· ∈ D.last)).card ≤ D.sides.card := by
    refine card_le_card_of_injOn D.side (fun v hv => h.defined v (hr.1 (mem_filter.mp hv).1)) ?_
    intro x hx y hy hs
    exact h.bottom x (hr.1 (mem_filter.mp hx).1) y (hr.1 (mem_filter.mp hy).1) hs
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hu : (R.filter (· ∉ D.last)).card ≤ D.sides.card := by
    refine card_le_card_of_injOn D.side (fun v hv => h.defined v (hr.1 (mem_filter.mp hv).1)) ?_
    intro x hx y hy hs
    obtain ⟨hx,hnx⟩ := mem_filter.mp hx
    obtain ⟨hy,hny⟩ := mem_filter.mp hy
    exact hr.2 x hx y hy hnx hny (h.upper x (hr.1 hx) y (hr.1 hy) hs hnx hny)
  have := card_filter_add_card_filter_not (s := R) (· ∈ D.last)
  omega

theorem anchor_reduction_size {D : SideData} {R : Finset ℕ} {k : ℕ}
    (h : SideRules D) (hr : removal D R) (hs : D.sides.card + 1 ≤ 5*k) :
    (D.X.image D.group).card + 2 ≤ 10*k ∧ R.card + 2 ≤ 10*k := by
  let f (a : ℕ) := if ha : a ∈ D.X.image D.group then (mem_image.mp ha).choose else a
  have hf (a : ℕ) (ha : a ∈ D.X.image D.group) :
      f a ∈ D.X ∧ D.group (f a) = a := by
    simp only [f,dite_eq_left ha]
    exact (mem_image.mp ha).choose_spec
  let A := (D.X.image D.group).image f
  have hr' : removal D A := by
    constructor
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact (hf _ ha).1
    intro x hx y hy _ _ he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [(hf a ha).2,(hf b hb).2] at he
    exact congrArg f he
  have hcard : A.card = (D.X.image D.group).card := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact (hf x hx).2.symm.trans ((congrArg D.group he).trans (hf y hy).2)
  have := counts h hr
  have := counts h hr'
  omega

end MarkedSplits
