module

public import IncompleteDistance.Model

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {C D : Clade n} {g : ℝ} {x y z : Fin n}

theorem observed_comm {E : Mask n} : observed E x y ↔ observed E y x := or_comm

@[simp] theorem mem_rest : x ∈ rest a ↔ x ≠ a := by simp [rest]

theorem Tree.distance_symm (T : Tree n a) : symmetric T.distance := by
  intro u v
  have h : T.lca u v = T.lca v u := by simp [Tree.lca, and_comm]
  by_cases e : u = v
  · simp [e]
  simp only [Tree.distance, e, Ne.symm e, ite_false, h, add_comm (T.height {u})]
  split_ifs <;> grind

namespace Tree.Valid

theorem mem (v : T.Valid g) (hc : C ∈ T.clades) : C.Nonempty ∧ C ⊆ rest a :=
  v.2.2.2.1 C hc

theorem off (v : T.Valid g) (hc : C ∈ T.clades) (hx : x ∈ C) : x ≠ a :=
  mem_rest.mp ((v.mem hc).2 hx)

theorem nested (v : T.Valid g) (hc : C ∈ T.clades) (hd : D ∈ T.clades)
    (hx : x ∈ C) (hy : x ∈ D) : C ⊆ D ∨ D ⊆ C := by
  rcases v.2.2.2.2.1 C hc D hd with h|h|h
  · exact .inl h
  · exact .inr h
  · exact False.elim (disjoint_left.mp h hx hy)

theorem binary (v : T.Valid g) (hc : C ∈ T.clades) (h : 1 < C.card) :
    ∃ L ∈ T.clades, ∃ R ∈ T.clades, L ∪ R = C ∧ Disjoint L R :=
  v.2.2.2.2.2.1 C hc h

theorem depth (v : T.Valid g) (hc : C ∈ T.clades) (hd : D ∈ T.clades) (h : C ⊂ D) :
    T.height D < T.height C ∧ (1 < C.card → g ≤ T.height C - T.height D) :=
  v.2.2.2.2.2.2 C hc D hd h

theorem below (hc : C ∈ T.clades) (hx : x ∈ C) (hy : y ∈ C) : T.lca x y ⊆ C :=
  Finset.inf_le (f := id) (show C ∈ T.clades.filter (fun S => x ∈ S ∧ y ∈ S)
    from mem_filter.mpr ⟨hc,hx,hy⟩)

theorem ancestor (v : T.Valid g) (hx : x ≠ a) (hy : y ≠ a) :
    T.lca x y ∈ T.clades ∧ x ∈ T.lca x y ∧ y ∈ T.lca x y := by
  let F := T.clades.filter (fun S => x ∈ S ∧ y ∈ S)
  have hf : F.Nonempty := ⟨_,mem_filter.mpr ⟨v.1,mem_rest.mpr hx,mem_rest.mpr hy⟩⟩
  obtain ⟨M,hM,hmin⟩ := exists_min_image F Finset.card hf
  obtain ⟨hm,hxM,hyM⟩ := mem_filter.mp hM
  have eq : T.lca x y = M := by
    refine Subset.antisymm (below hm hxM hyM) (Finset.le_inf ?_)
    intro N hn
    obtain ⟨hN,hxN,_⟩ := mem_filter.mp hn
    rcases v.nested hm hN hxM hxN with h|h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmin N hn)).symm.subset
  exact eq.symm ▸ (show M ∈ T.clades ∧ x ∈ M ∧ y ∈ M from ⟨hm,hxM,hyM⟩)

theorem span (v : T.Valid g) (hL : C ∈ T.clades) (hR : D ∈ T.clades)
    (h : C ∪ D ∈ T.clades) (dis : Disjoint C D) (hx : x ∈ C) (hy : y ∈ D) :
    T.lca x y = C ∪ D := by
  obtain ⟨hm,hu,hv⟩ := v.ancestor (v.off hL hx) (v.off hR hy)
  apply Subset.antisymm (below h (mem_union_left _ hx) (mem_union_right _ hy))
  apply union_subset
  · exact (v.nested hL hm hx hu).resolve_right fun s => disjoint_left.mp dis (s hv) hy
  · exact (v.nested hR hm hy hv).resolve_right fun s => disjoint_left.mp dis hx (s hu)

theorem witness (v : T.Valid g) (hc : C ∈ T.clades) (h : 1 < C.card) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ T.lca x y = C := by
  obtain ⟨L,hL,R,hR,rfl,dis⟩ := v.binary hc h
  obtain ⟨u,hu⟩ := (v.mem hL).1
  obtain ⟨w,hw⟩ := (v.mem hR).1
  exact ⟨u,mem_union_left _ hu,w,mem_union_right _ hw,
    fun e => disjoint_left.mp dis (e ▸ hu) hw,v.span hL hR hc dis hu hw⟩

theorem apart (v : T.Valid g) (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a)
    (h : z ∉ T.lca x y) : T.lca x y ⊂ T.lca x z := by
  obtain ⟨hm,hu,_⟩ := v.ancestor hx hy
  obtain ⟨hn,hw,ht⟩ := v.ancestor hx hz
  have ne : ¬ T.lca x z ⊆ T.lca x y := fun s => h (s ht)
  exact ⟨(v.nested hm hn hu hw).resolve_right ne, ne⟩

theorem triple (v : T.Valid g) (hx : x ≠ a) (hy : y ≠ a) (_hz : z ≠ a) (hne : x ≠ y) :
    z ∉ T.lca x y ∨ y ∉ T.lca x z ∨ x ∉ T.lca y z := by
  by_contra! bad
  obtain ⟨hm,hu,hw⟩ := v.ancestor hx hy
  obtain ⟨L,hL,R,hR,he,dis⟩ := v.binary hm (one_lt_card.mpr ⟨x,hu,y,hw,hne⟩)
  have aux (S : Clade n) (hs : S ∈ T.clades) (ht : z ∈ S) :
      x ∈ S ↔ y ∈ S :=
    ⟨fun h => below hs h ht bad.2.1,fun h => below hs h ht bad.2.2⟩
  have no (S : Clade n) (hs : S ∈ T.clades) (sub : ¬ T.lca x y ⊆ S) :
      x ∉ S ∨ y ∉ S := by
    by_contra! hh
    exact sub (below hs hh.1 hh.2)
  rw [← he,mem_union] at hu hw
  have hb := bad.1
  rw [← he,mem_union] at hb
  have sl : ¬ T.lca x y ⊆ L := fun s => by
    obtain ⟨u,k⟩ := (v.mem hR).1
    exact disjoint_left.mp dis (s (he ▸ mem_union_right L k)) k
  have sr : ¬ T.lca x y ⊆ R := fun s => by
    obtain ⟨u,k⟩ := (v.mem hL).1
    exact disjoint_left.mp dis k (s (he ▸ mem_union_left R k))
  have nl := no L hL sl
  have nr := no R hR sr
  rcases hb with hl|hr
  · have h := aux L hL hl
    tauto
  · have h := aux R hR hr
    tauto

end Tree.Valid

theorem Tree.lca_comm (T : Tree n a) (x y : Fin n) : T.lca x y = T.lca y x := by
  simp [Tree.lca, and_comm]

theorem Tree.Valid.deep (v : T.Valid g) (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a)
    (hne : x ≠ y) (h : z ∉ T.lca x y) :
    T.lca x z = T.lca y z ∧ g ≤ T.height (T.lca x y) - T.height (T.lca x z) := by
  obtain ⟨hm,hu,hw⟩ := v.ancestor hx hy
  obtain ⟨hn,_,ht⟩ := v.ancestor hx hz
  have hs := v.apart hx hy hz h
  have hs' := v.apart hy hx hz (by rwa [T.lca_comm y x])
  rw [T.lca_comm y x] at hs'
  exact ⟨Subset.antisymm (Tree.Valid.below (v.ancestor hy hz).1 (hs'.1 hu)
    (v.ancestor hy hz).2.2) (Tree.Valid.below hn (hs.1 hw) ht),
    (v.depth hm hn hs).2 (one_lt_card.mpr ⟨x,hu,y,hw,hne⟩)⟩

theorem Tree.Valid.subclades {U : Tree n a} (v : T.Valid g) (w : U.Valid g)
    (h : ∀ i j k, [a,i,j,k].Nodup → k ∉ T.lca i j → k ∉ U.lca i j) :
    T.clades ⊆ U.clades := by
  intro C hc
  by_cases nn : 1 < C.card
  · obtain ⟨i,hi,j,hj,neq,eq⟩ := v.witness hc nn
    have si := v.off hc hi
    have sj := v.off hc hj
    suffices C = U.lca i j by rw [this]; exact (w.ancestor si sj).1
    refine Subset.antisymm ?_ ?_
    · intro k hk
      by_contra hout
      obtain ⟨hm,hu,hv⟩ := w.ancestor si sj
      have sk := v.off hc hk
      have hik : i ≠ k := by rintro rfl; contradiction
      have hjk : j ≠ k := by rintro rfl; contradiction
      rcases v.triple si sj sk neq with h1|h2|h3
      · exact h1 (eq.symm ▸ hk)
      · have hz := h i k j (by simp; grind) h2
        exact hz ((w.apart si sj sk hout).1 hv)
      · have hz := h j k i (by simp; grind) h3
        rw [U.lca_comm i j] at hout hu
        exact hz ((w.apart sj si sk hout).1 hu)
    · intro k hk
      by_contra out
      have sk := w.off (w.ancestor si sj).1 hk
      apply h i j k _ (by rwa [eq]) hk
      simp
      grind
  · have eq := card_eq_one.mp (show C.card = 1 from
      le_antisymm (le_of_not_gt nn) (card_pos.mpr (v.mem hc).1))
    obtain ⟨i,rfl⟩ := eq
    exact w.2.2.1 i (v.off hc (mem_singleton_self i))

end IncompleteDistance
