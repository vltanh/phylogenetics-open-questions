module

public import CommonOutgroup.Classes
public import CommonOutgroup.Reduction

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hierarchy V}
    {x y z : Taxon V} {S : Finset (Taxon V)} {R : Finset (Triple V)}

theorem group_complement (hh : IsTree H) (hs : S ∈ H)
    (hsize : 2 ≤ (S \ relatives H S x).card) :
    IsTree (insert (S \ relatives H S x) H) := by
  let K := relatives H S x
  let T := S \ K
  have aux (U : Finset (Taxon V)) (hu : U ∈ H) :
      T ⊆ U ∨ U ⊆ T ∨ Disjoint T U := by
    rcases hh.2.2 S hs U hu with su | us | h
    · exact .inl (sdiff_subset.trans su)
    · by_cases e : S ⊆ U
      · exact .inl (sdiff_subset.trans e)
      by_cases d : Disjoint U K
      · exact .inr (.inl fun _ hz => mem_sdiff.mpr
          ⟨us hz, disjoint_left.mp d hz⟩)
      obtain ⟨w,hw,hwk⟩ := not_disjoint_iff.mp d
      have sub : U ⊆ K := by
        intro y hy
        have h : y ∈ relatives H S w := mem_relatives.mpr
          ⟨us hy, .inr ⟨U,hu,hw,hy,e⟩⟩
        exact class_nested hh hwk h
      exact .inr (.inr (Disjoint.mono_right sub sdiff_disjoint))
    · exact .inr (.inr (Disjoint.mono_left sdiff_subset h))
  refine ⟨mem_insert_of_mem hh.1,?_,?_⟩
  · intro U h
    rcases mem_insert.mp h with rfl | hu
    · exact hsize
    · exact hh.2.1 _ hu
  · intro U hu W hw
    rcases mem_insert.mp hu with rfl | hU <;> rcases mem_insert.mp hw with rfl | hW
    · exact .inl (Subset.refl _)
    · exact aux _ hW
    · rcases aux _ hU with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h.symm)
    · exact hh.2.2 _ hU _ hW

theorem resolve_other (hh : IsTree H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : (x,y,z) ∉ shown H) :
    ∃ K, IsTree K ∧ shown H ⊆ shown K ∧
      ((x,z,y) ∈ shown K ∨ (z,y,x) ∈ shown K) := by
  obtain ⟨S,hs,hx,hy,hz,hmin⟩ := minimal_cluster hh x y z
  have hp : y ∉ relatives H S x := by
    intro h
    obtain ⟨U,hU,hxu,hyu,hu⟩ := (mem_relatives.mp h).2.resolve_left hxy
    exact ht (mem_shown.mpr ⟨hxy,U,hU,hxu,hyu,fun hzu => hu (hmin U hU hxu hyu hzu)⟩)
  by_cases hf : z ∈ relatives H S x
  · obtain ⟨U,hU,hxu,hzu,hu⟩ := (mem_relatives.mp hf).2.resolve_left hxz
    exact ⟨H,hh,Subset.refl _,.inl (mem_shown.mpr
      ⟨hxz,U,hU,hxu,hzu,fun hyu => hu (hmin U hU hxu hyu hzu)⟩)⟩
  let T := S \ relatives H S x
  have hyt : y ∈ T := mem_sdiff.mpr ⟨hy,hp⟩
  have hzt : z ∈ T := mem_sdiff.mpr ⟨hz,hf⟩
  have hsz := one_lt_card.mpr ⟨y,hyt,z,hzt,hyz⟩
  refine ⟨insert T H, group_complement hh hs hsz,?_,.inr (mem_shown.mpr
    ⟨hyz.symm,T,mem_insert_self _ _,hzt,hyt,
      fun h => (mem_sdiff.mp h).2 (in_class H hx)⟩)⟩
  rintro ⟨u,v,w⟩ h
  obtain ⟨hne,U,hU,hu,hv,hw⟩ := mem_shown.mp h
  exact mem_shown.mpr ⟨hne,U,mem_insert_of_mem hU,hu,hv,hw⟩

theorem probe_size (R : Finset (Triple V)) :
    (probes R).card ≤ Fintype.card (Taxon V) ^ 3 + 1 := by
  classical
  refine (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (card_filter_le _ _)) _ |>.trans ?_)
  simp [Triple,pow_succ,mul_assoc]

theorem probe_sound (hh : IsTree H) (hf : R ⊆ shown H) :
    ∀ U ∈ probes R, IsTree U ∧ R ⊆ shown U := by
  classical
  intro U hu
  rcases mem_insert.mp hu with rfl | h
  · exact ⟨run_tree hh _, run_fits hh hf⟩
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  have h' := (mem_filter.mp ht).2
  exact ⟨h'.1,(subset_insert _ _).trans h'.2⟩

theorem probe_contains {t : Triple V} (hh : IsTree H) (hf : R ⊆ shown H)
    (ht : t ∈ shown H) :
    ∃ U ∈ probes R, t ∈ shown U := by
  classical
  have h : insert t R ⊆ shown H := insert_subset ht hf
  have h' := run_fits hh h
  exact ⟨_, mem_insert_of_mem (mem_image.mpr ⟨t,mem_filter.mpr
    ⟨mem_univ _,run_tree hh _,h'⟩,rfl⟩), h' (mem_insert_self _ _)⟩

omit [DecidableEq V] in
theorem mem_shared {F : Finset (Hierarchy V)} {t : Triple V} :
    t ∈ shared F ↔ ∀ U ∈ F, t ∈ shown U := by
  simp [shared]

omit [DecidableEq V] in
theorem mem_forced {t : Triple V} :
    t ∈ forced R ↔ ∀ U, IsTree U → R ⊆ shown U → t ∈ shown U := by
  simp [forced]

theorem probe_intersection (hh : IsTree H) (hf : R ⊆ shown H) :
    shared (probes R) = forced R := by
  classical
  have hs := probe_sound hh hf
  apply Subset.antisymm
  · rintro ⟨x,y,z⟩ ht
    have hu := mem_shared.mp ht
    obtain ⟨hxy,hxz,hyz⟩ := proper_shown _ _
      (hu (runBUILD R) (mem_insert_self _ _))
    apply mem_forced.mpr
    intro K hk hfit
    by_contra hn
    obtain ⟨T,hT,hsub,he⟩ := resolve_other hk hxy hxz hyz hn
    rcases he with e | e
    · obtain ⟨U,hU,h⟩ := probe_contains hT (hfit.trans hsub) e
      exact different_split (hs U hU).1 (displays_symm (mem_shown.mp (hu U hU)).2)
        (displays_symm (mem_shown.mp h).2)
    · obtain ⟨U,hU,h⟩ := probe_contains hT (hfit.trans hsub) e
      exact different_split (hs U hU).1 (mem_shown.mp (hu U hU)).2 (mem_shown.mp h).2
  · intro t ht
    exact mem_shared.mpr fun U hU =>
      mem_forced.mp ht U (hs U hU).1 (hs U hU).2

end

end CommonOutgroup
