module

public import CommonOutgroup.Cut

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

open Relation
variable {V : Type*} {R : Finset (Triple V)} {A S T : Finset (Taxon V)} {x y : Taxon V}

theorem mem_piece :
    y ∈ piece R S x ↔ y ∈ S ∧ ReflTransGen (Link R S) x y := by
  simp [piece]

theorem path_symm (h : ReflTransGen (Link R S) x y) :
    ReflTransGen (Link R S) y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨ha,hb,z,hz,ht⟩ := he
    exact ih.head ⟨hb,ha,z,hz,ht.symm⟩

theorem member_center (hx : x ∈ piece R S y) : piece R S x = piece R S y := by
  have h := (mem_piece.mp hx).2
  ext z
  rw [mem_piece,mem_piece]
  exact ⟨fun f => ⟨f.1,h.trans f.2⟩, fun f => ⟨f.1,(path_symm h).trans f.2⟩⟩

theorem child_subset (h : Child R S T) : T ⊆ S := by
  obtain ⟨_,_,rfl⟩ := h
  exact fun _ hx => (mem_piece.mp hx).1

theorem call_subset (h : Call R S T) : T ⊆ S := by
  induction h with
  | refl => exact Subset.refl _
  | tail _ h ih => exact (child_subset h).trans ih

theorem comparable_calls (hs : Call R A S) (ht : Call R A T) (hx : x ∈ S)
    (hy : x ∈ T) : Call R S T ∨ Call R T S := by
  induction hs with
  | refl => exact .inl ht
  | @tail U W _ step ih =>
    rcases ih (child_subset step hx) with h | h
    · rcases h.cases_head with e | ⟨Z,hz,ht'⟩
      · subst T
        exact .inr (.single step)
      · have hw := call_subset ht' hy
        obtain ⟨_,_,rfl⟩ := step
        obtain ⟨_,_,rfl⟩ := hz
        rw [← member_center hx, member_center hw]
        exact .inl ht'
    · exact .inr (h.tail step)

theorem mem_relatives {H : Hierarchy V} :
    y ∈ relatives H S x ↔
      y ∈ S ∧ (x = y ∨ ∃ U ∈ H, x ∈ U ∧ y ∈ U ∧ ¬ S ⊆ U) := by
  simp [relatives]

variable [Fintype V] {H : Hierarchy V}

theorem path_cluster (hh : IsTree H) (hf : R ⊆ shown H)
    (hp : ReflTransGen (Link R S) x y) (hne : x ≠ y) :
    ∃ U ∈ H, x ∈ U ∧ y ∈ U ∧ ¬ S ⊆ U := by
  induction hp with
  | refl => exact False.elim (hne rfl)
  | @tail u v _ he ih =>
    obtain ⟨_,_,z,hz,ht⟩ := he
    have hd : Displays H u v z := ht.elim (fun h => (mem_shown.mp (hf h)).2)
      (fun h => displays_symm (mem_shown.mp (hf h)).2)
    obtain ⟨D,hD,hu,hv,hz'⟩ := hd
    by_cases hu' : x = u
    · subst u
      exact ⟨D,hD,hu,hv,fun f => hz' (f hz)⟩
    obtain ⟨U,hU,hx,hu'',hs⟩ := ih hu'
    rcases laminar_overlap hh hD hU hu hu'' with h | h
    · exact ⟨U,hU,hx,h hv,hs⟩
    · exact ⟨D,hD,h hx,hv,fun f => hz' (f hz)⟩

theorem proper_class (hh : IsTree H)
    (hs : 2 ≤ S.card) (x : Taxon V) : relatives H S x ⊂ S := by
  classical
  refine ⟨fun _ hy => (mem_relatives.mp hy).1, ?_⟩
  intro h
  let F := H.filter fun U => x ∈ U ∧ ¬ S ⊆ U
  obtain ⟨y,hy,hne⟩ := exists_mem_ne hs x
  obtain ⟨U,hU,hxu,_,hns⟩ := (mem_relatives.mp (h hy)).2.resolve_left hne.symm
  obtain ⟨D,hD,hmax⟩ := exists_max_image F card ⟨U, mem_filter.mpr ⟨hU,hxu,hns⟩⟩
  obtain ⟨hd,hxd,hsub⟩ := mem_filter.mp hD
  apply hsub
  intro z hz
  by_cases e : x = z
  · exact e ▸ hxd
  obtain ⟨W,hw,hxw,hzw,hsw⟩ := (mem_relatives.mp (h hz)).2.resolve_left e
  rcases laminar_overlap hh hw hd hxw hxd with hwd | hdw
  · exact hwd hzw
  · have eq := eq_of_subset_of_card_le hdw (hmax W (mem_filter.mpr ⟨hw,hxw,hsw⟩))
    exact eq.symm ▸ hzw

theorem proper_piece (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : 2 ≤ S.card) (x : Taxon V) : piece R S x ⊂ S := by
  refine ⟨fun _ hy => (mem_piece.mp hy).1, fun h => (proper_class hh hs x).2 ?_⟩
  intro y hy
  exact mem_relatives.mpr ⟨hy, or_iff_not_imp_left.mpr fun hne =>
    path_cluster hh hf (mem_piece.mp (h hy)).2 hne⟩

theorem mem_run : S ∈ runBUILD R ↔ 2 ≤ S.card ∧ Call R univ S := by
  classical
  simp [runBUILD]

theorem run_tree (hh : IsTree H) (R : Finset (Triple V)) : IsTree (runBUILD R) := by
  refine ⟨mem_run.mpr ⟨hh.2.1 _ hh.1,.refl⟩, fun _ h => (mem_run.mp h).1, ?_⟩
  intro S hs T ht
  by_cases hd : Disjoint S T
  · exact .inr (.inr hd)
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hd
  rcases comparable_calls (mem_run.mp hs).2 (mem_run.mp ht).2 hx hy with h | h
  · exact .inr (.inl (call_subset h))
  · exact .inl (call_subset h)

theorem run_aho (hh : IsTree H) (hf : R ⊆ shown H) : AhoTree R (runBUILD R) := by
  refine ⟨run_tree hh R, ?_⟩
  intro S hs x hx y hy hne
  obtain ⟨hsize,hs'⟩ := mem_run.mp hs
  constructor
  · rintro ⟨T,ht,hsub,hxt,hyt⟩
    have desc := (comparable_calls hs' (mem_run.mp ht).2 hx hxt).resolve_right
      (fun h => hsub.2 (call_subset h))
    obtain ⟨U,hU,hd⟩ := desc.cases_head.resolve_left (fun h => hsub.2 (subset_of_eq h))
    obtain ⟨_,_,rfl⟩ := hU
    exact (path_symm (mem_piece.mp (call_subset hd hxt)).2).trans
      (mem_piece.mp (call_subset hd hyt)).2
  · intro h
    have hx' : x ∈ piece R S x := mem_piece.mpr ⟨hx,.refl⟩
    have hy' : y ∈ piece R S x := mem_piece.mpr ⟨hy,h⟩
    exact ⟨piece R S x, mem_run.mpr ⟨one_lt_card.mpr ⟨x,hx',y,hy',hne⟩,
      hs'.tail ⟨x,hx,rfl⟩⟩, proper_piece hh hf hsize x, hx', hy'⟩

end

end CommonOutgroup
