module
public import BackboneSplits.Graft

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {V C s f e : Finset α} {x a : α} {F : α → Finset α}

lemma strict_lifts (hn : Nested T) (hf : f ∈ T) (hs : s ∈ T)
    (hp : (f ∩ C).Nonempty) (hl : f ∩ C ⊂ s ∩ C) : f ⊆ s := by
  rcases hn _ hf _ hs with h|h|h
  · exact h
  · exact False.elim (hl.2 (inter_subset_inter h Subset.rfl))
  obtain ⟨y,hy⟩ := hp
  exact False.elim (disjoint_left.mp h (mem_inter.mp hy).1 (mem_inter.mp (hl.1 hy)).1)

lemma grow_singles (hx : x ∉ C) (hf : (f ∩ C).Nonempty) (hh : Singletons T C) :
    Singletons (graft T x f) C := by
  intro s hs he
  rcases graft_cases hs with rfl|rfl|⟨t,ht,rfl⟩
  · exact ⟨_,rfl⟩
  · exact False.elim (hf.ne_empty he)
  rw [grow_cap hx] at he
  have h : ¬ f ⊆ t := by
    intro h
    exact (hf.mono (inter_subset_inter h Subset.rfl)).ne_empty he
  rw [grow,ite_eq_right h]
  exact hh _ ht he

lemma extend_step (hT : Extends V C a B T F) (hx : x ∉ V) (hc : C ⊆ V)
    (hf : f ∈ T) (hat : Attaches (graft T x f) C x (F x)) :
    Extends (insert x V) C a B (graft T x f) F := by
  have hn : x ∉ C := fun h => hx (hc h)
  refine ⟨graft_binary hT.1 hx hf, (graft_trace hn hf).trans hT.2.1,?_⟩
  intro y hy
  by_cases he : y = x
  · subst y; exact hat
  have hv := mem_sdiff.mp hy
  exact graft_preserve hn he f (hT.2.2 y (mem_sdiff.mpr
    ⟨(mem_insert.mp hv.1).resolve_left he,hv.2⟩))

lemma realize_lift (hB : Binary C a B) (hc : C ⊆ V) (hF : ∀ y ∈ V \ C, F y ∈ B)
    (hsv : s ⊆ V) (he : s ∩ C ∈ B)
    (hp : ∀ y ∈ V \ C, y ∈ s → F y ⊆ s ∩ C)
    (hm : ∀ y ∈ V \ C, y ∉ s → ¬ F y ⊂ s ∩ C) :
    ∃ T, Extends V C a B T F ∧ Singletons T C ∧ s ∈ T := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hv : V ⊆ C
    · obtain rfl : V = C := Subset.antisymm hv hc
      rw [inter_eq_left.mpr hsv] at he
      refine ⟨B,⟨hB,trace_id hB,by simp⟩,?_,he⟩
      intro t ht h
      rw [inter_eq_left.mpr (binary_sub hB ht)] at h
      exact False.elim ((binary_nonempty hB ht).ne_empty h)
    obtain ⟨x,hx,hxc⟩ := Finset.not_subset.mp hv
    have hx' := mem_sdiff.mpr ⟨hx,hxc⟩
    have hxB := hF x hx'
    have hvc : C ⊆ V.erase x := fun y hy =>
      mem_erase.mpr ⟨fun h => hxc (h ▸ hy), hc hy⟩
    have old (y : α) (hy : y ∈ V.erase x \ C) : y ∈ V \ C :=
      mem_sdiff.mpr ⟨erase_subset _ _ (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
    have hes : s.erase x ∩ C = s ∩ C := by
      rw [erase_inter, erase_eq_of_notMem (fun h => hxc (mem_inter.mp h).2)]
    obtain ⟨T,hT,h1,hs⟩ := ih (V.erase x) (erase_ssubset hx) hvc
      (fun y hy => hF y (old y hy)) (erase_subset_erase x hsv)
      (by rwa [hes])
      (by rw [hes]; exact fun y hy h => hp y (old y hy) (erase_subset _ _ h))
      (by
        rw [hes]
        intro y hy h
        apply hm _ (old _ hy)
        exact fun hh => h (mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1,hh⟩))
    have choose : ∃ f ∈ T, f ∩ C = F x ∧ (F x = s ∩ C → f = s.erase x) := by
      by_cases heq : F x = s ∩ C
      · exact ⟨_,hs,hes.trans heq.symm,fun _ => rfl⟩
      rw [← hT.2.1] at hxB
      obtain ⟨_,f,hf,hf'⟩ := trace_mem.mp hxB
      exact ⟨f,hf,hf',fun h => False.elim (heq h)⟩
    obtain ⟨f,hf,hfC,heq⟩ := choose
    have hfp : (f ∩ C).Nonempty := hfC.symm ▸ binary_nonempty hB hxB
    have hat := graft_attach (notMem_erase x V) hvc (binary_sub hT.1 hf) hf hfp
    rw [hfC] at hat
    have ext' := extend_step hT (notMem_erase x V) hvc hf hat
    rw [insert_erase hx] at ext'
    refine ⟨_,ext',grow_singles hxc hfp h1,?_⟩
    have step := graft_old hs x f
    by_cases hxs : x ∈ s
    · have hsub : f ⊆ s.erase x := by
        by_cases he' : F x = s ∩ C
        · exact (heq he').subset
        apply strict_lifts (binary_nested hT.1) hf hs hfp
        rw [hfC,hes]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hp _ hx' hxs,he'⟩
      rwa [grow,ite_eq_left hsub,insert_erase hxs] at step
    · by_cases he' : F x = s ∩ C
      · have ha := heq he'
        rw [erase_eq_of_notMem hxs] at ha
        rw [← ha]
        exact graft_edge _ _ _
      have hns : ¬ f ⊆ s.erase x := by
        intro h
        have hh := inter_subset_inter h (Subset.rfl : C ⊆ C)
        rw [hfC,hes] at hh
        exact hm x hx' hxs (Finset.ssubset_iff_subset_ne.mpr ⟨hh,he'⟩)
      rwa [grow,ite_eq_right hns,erase_eq_of_notMem hxs] at step

lemma realize (hB : Binary C a B) (hc : C ⊆ V) (hF : ∀ y ∈ V \ C, F y ∈ B) :
    ∃ T, Extends V C a B T F ∧ Singletons T C := by
  have he : V.erase a ∩ C = C.erase a := by rw [erase_inter, inter_eq_right.mpr hc]
  obtain ⟨T,hT,h1,_⟩ := realize_lift hB hc hF (erase_subset a V) (by rw [he]; exact hB.2.2.2.2.1)
    (by
      rw [he]
      intro y hy _ z hz
      exact mem_erase.mpr ⟨fun h => binary_no hB (hF _ hy) (h ▸ hz), binary_sub hB (hF _ hy) hz⟩)
    (by
      intro y hy h
      exact False.elim (h (mem_erase.mpr
        ⟨fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hB.1),(mem_sdiff.mp hy).1⟩)))
  exact ⟨T,hT,h1⟩

lemma realize_hanging (hB : Binary C a B) (hc : C ⊆ V) (hF : ∀ y ∈ V \ C, F y ∈ B)
    (hs : s ⊆ V \ C) (hn : s.Nonempty) (he : ∀ y ∈ s, F y = e) :
    ∃ T, Extends V C a B T F ∧ s ∈ T := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    obtain ⟨x,hx⟩ := hn
    obtain ⟨hxv,hxc⟩ := mem_sdiff.mp (hs hx)
    by_cases hh : (s.erase x).Nonempty
    · have hvc : C ⊆ V.erase x := fun y hy =>
        mem_erase.mpr ⟨fun h => hxc (h ▸ hy), hc hy⟩
      have hh' : s.erase x ⊆ V.erase x \ C := by
        intro y hy
        obtain ⟨hne,hys⟩ := mem_erase.mp hy
        obtain ⟨hyv,hyc⟩ := mem_sdiff.mp (hs hys)
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hyv⟩,hyc⟩
      obtain ⟨T,hT,ht⟩ := ih (V.erase x) (erase_ssubset hxv) hvc
        (fun y hy => hF y (mem_sdiff.mpr
          ⟨erase_subset _ _ (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩))
        hh' hh (fun y hy => he y (erase_subset _ _ hy))
      have hg := graft_binary hT.1 (notMem_erase x V) ht
      have hg' := graft_old ht x (s.erase x)
      rw [grow,ite_eq_left Subset.rfl,insert_erase hx] at hg'
      obtain ⟨y,hy⟩ := hh
      have hy' := graft_preserve hxc (mem_erase.mp hy).1 (s.erase x) (hT.2.2 y (hh' hy))
      rw [he _ (erase_subset _ _ hy), ← he _ hx] at hy'
      have h0 : s ∩ C = ∅ := eq_empty_of_forall_notMem (fun _ h =>
        (mem_sdiff.mp (hs (mem_inter.mp h).1)).2 (mem_inter.mp h).2)
      have hat := hanging_same (binary_nested hg) hy' hg' h0 (erase_subset _ _ hy) hx
      have ext' := extend_step hT (notMem_erase x V) hvc ht hat
      rw [insert_erase hxv] at ext'
      exact ⟨_,ext',hg'⟩
    · obtain ⟨T,hT,_⟩ := realize hB hc hF
      have hx' : x ≠ a := fun h => hxc (h.symm ▸ hB.1)
      have h0 := not_nonempty_iff_eq_empty.mp hh
      have hsx := insert_erase hx
      rw [h0,insert_empty_eq] at hsx
      rw [← hsx]
      exact ⟨_,hT,hT.1.2.2.2.1 x hxv hx'⟩

end BackboneSplitsProof
