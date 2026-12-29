module

public import CommonOutgroup.Calls

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V : Type*} {R : Finset (Triple V)} {S : Finset (Taxon V)}
    {x y z w : Taxon V} {H B : Hierarchy V}

theorem proper_shown [Fintype V] (H : Hierarchy V) : Proper (shown H) := by
  rintro ⟨x,y,z⟩ ht
  obtain ⟨hne,hd⟩ := mem_shown.mp ht
  exact ⟨hne,displays_ne_right hd⟩

variable [Fintype V]

theorem minimal_cluster (hb : IsTree B) (x y z : Taxon V) :
    ∃ S ∈ B, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧
      ∀ U ∈ B, x ∈ U → y ∈ U → z ∈ U → S ⊆ U := by
  classical
  let F := B.filter fun U => x ∈ U ∧ y ∈ U ∧ z ∈ U
  obtain ⟨S,hs,hmin⟩ := exists_min_image F card
    ⟨univ, mem_filter.mpr ⟨hb.1,mem_univ _,mem_univ _,mem_univ _⟩⟩
  obtain ⟨hs',hx,hy,hz⟩ := mem_filter.mp hs
  refine ⟨S,hs',hx,hy,hz,?_⟩
  intro U hU hxu hyu hzu
  rcases laminar_overlap hb hs' hU hx hxu with h | h
  · exact h
  · exact subset_of_eq (eq_of_subset_of_card_le h (hmin U
      (mem_filter.mpr ⟨hU,hxu,hyu,hzu⟩))).symm

theorem aho_fits (hb : AhoTree R B) (hr : Proper R) : R ⊆ shown B := by
  rintro ⟨x,y,z⟩ ht
  have hne : x ≠ y := (hr _ ht).1
  obtain ⟨S,hs,hx,hy,hz,hmin⟩ := minimal_cluster hb.1 x y z
  obtain ⟨U,hU,hsub,hxu,hyu⟩ := (hb.2 S hs x hx y hy hne).mpr
    (.single ⟨hx,hy,z,hz,Or.inl ht⟩)
  exact mem_shown.mpr ⟨hne, U,hU,hxu,hyu,fun hzu => hsub.2 (hmin U hU hxu hyu hzu)⟩

theorem run_fits (hh : IsTree H) (hf : R ⊆ shown H) : R ⊆ shown (runBUILD R) := by
  exact aho_fits (run_aho hh hf) (fun _ ht => proper_shown H _ (hf ht))

theorem different_split (hb : IsTree B) (hd : Displays B x y z) :
    ¬ Displays B z y x := by
  obtain ⟨U,hU,hx,hy,hz⟩ := hd
  rintro ⟨W,hW,hz',hy',hx'⟩
  rcases laminar_overlap hb hU hW hy hy' with h | h
  · exact hx' (h hx)
  · exact hz (h hz')

theorem loss_witness (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hxy : (x,y,z) ∈ shown B) (hl : (x,y,z) ∉ shown H) :
    ∃ w, (x,z,w) ∈ shown H ∧ (x,z,w) ∉ shown B ∧ y ≠ w := by
  obtain ⟨S,hs,hx,hy,hz,hmin⟩ := minimal_cluster hb.1 x y z
  obtain ⟨hne,C,hC,hxc,hyc,hzc⟩ := mem_shown.mp hxy
  have hsub : C ⊂ S :=
    ⟨(laminar_overlap hb.1 hC hs hxc hx).resolve_right (fun h => hzc (h hz)),
      fun h => hzc (h hz)⟩
  have hp := (hb.2 S hs x hx y hy hne).mp ⟨C,hC,hsub,hxc,hyc⟩
  obtain ⟨U,hU,hxu,hyu,hsu⟩ := path_cluster hh hf hp hne
  have hzu : z ∈ U := by_contra fun h => hl (mem_shown.mpr ⟨hne,U,hU,hxu,hyu,h⟩)
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hsu
  have hxz : x ≠ z := fun e => hzc (e ▸ hxc)
  refine ⟨w, mem_shown.mpr ⟨hxz,U,hU,hxu,hzu,hw'⟩, ?_, fun e => hw' (e ▸ hyu)⟩
  intro h
  obtain ⟨_,W,hW,hxw,hzw,hww⟩ := mem_shown.mp h
  have hcw := (laminar_overlap hb.1 hC hW hxc hxw).resolve_right
    (fun f => hzc (f hzw))
  exact hww (hmin W hW hxw (hcw hyc) hzw hw)

end

end CommonOutgroup
