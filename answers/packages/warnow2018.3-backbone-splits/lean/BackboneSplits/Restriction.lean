module
public import BackboneSplits.Geometry

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T : SplitFamily α} {V C s t : Finset α} {x a : α}

private lemma erased_side (hs : s ⊆ V) (hs' : s.Nonempty) (hne : s ≠ {x}) :
    (s ∩ V.erase x).Nonempty := by
  by_contra he
  apply hne
  have h : ∀ a ∈ s, a = x := by
    intro a ha
    by_contra hne'
    exact he ⟨a,mem_inter.mpr ⟨ha,mem_erase.mpr ⟨hne',hs ha⟩⟩⟩
  obtain ⟨b,hb⟩ := hs'
  ext c
  rw [mem_singleton]
  exact ⟨h c, fun hc => by rw [hc, ← h b hb]; exact hb⟩

private lemma erased_inj (hs : s ⊆ V) (ht : t ⊆ V)
    (he : s ∩ V.erase x = t ∩ V.erase x) (hh : x ∈ s ↔ x ∈ t) : s = t := by
  ext z
  by_cases hzx : z = x
  · exact hzx ▸ hh
  constructor
  · intro hz
    have h : z ∈ s ∩ V.erase x := mem_inter.mpr ⟨hz,mem_erase.mpr ⟨hzx,hs hz⟩⟩
    exact (mem_inter.mp (he ▸ h : z ∈ t ∩ V.erase x)).1
  · intro hz
    have h : z ∈ t ∩ V.erase x := mem_inter.mpr ⟨hz,mem_erase.mpr ⟨hzx,ht hz⟩⟩
    rw [← he] at h
    exact (mem_inter.mp h).1

private lemma collision (sub : ∀ s ∈ T, s ⊆ V) (hs : s ∈ T) (ht : t ∈ T)
    (hn : (s ∩ V.erase x).Nonempty)
    (he : s ∩ V.erase x = t ∩ V.erase x) (hne : s ≠ t) :
    Attaches T (V.erase x) x (s ∩ V.erase x) := by
  have hh := mt (erased_inj (sub s hs) (sub t ht) he) hne
  by_cases hx : x ∈ s
  · exact ⟨hn,s,hs,t,ht,rfl,he.symm,hx,fun h => hh (iff_of_true hx h)⟩
  · exact ⟨hn,t,ht,s,hs,he.symm,rfl,by_contra (fun h => hh (iff_of_false hx h)),hx⟩

private lemma card_delete (h : Nested T) (sub : ∀ s ∈ T, s ⊆ V)
    (ne : ∀ s ∈ T, s.Nonempty) (x : α) :
    T.card ≤ (traceOn T (V.erase x)).card + 2 ∧
    ((traceOn T (V.erase x)).card + 1 < T.card →
      ∃ e, Attaches T (V.erase x) x e) := by
  let U := T.erase {x}
  let P := traceOn T (V.erase x)
  let f := fun s : Finset α => s ∩ V.erase x
  have hs (s : Finset α) (h : s ∈ U) := (mem_erase.mp h).2
  have hn (s : Finset α) (h : s ∈ U) := erased_side (sub s (hs s h))
    (ne s (hs s h)) (mem_erase.mp h).1
  have hm : Set.MapsTo f ↑U ↑P :=
    fun s h => trace_mem.mpr ⟨hn s h,s,hs s h,rfl⟩
  have hcard : T.card ≤ U.card+1 := by
    unfold U
    by_cases hx : {x} ∈ T
    · rw [card_erase_of_mem hx]; omega
    · rw [erase_eq_of_notMem hx]; omega
  change T.card ≤ P.card + 2 ∧ (P.card + 1 < T.card → _)
  by_cases hc : U.card ≤ P.card
  · exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨s,hsu,t,htu,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (not_le.mp hc) hm
  have hst := collision sub (hs s hsu) (hs t htu) (hn s hsu) he hne
  refine ⟨?_,fun _ => ⟨_,hst⟩⟩
  have hsmall : (U.erase s).card ≤ P.card := by
    apply card_le_card_of_injOn f (fun _ hu => hm (mem_erase.mp hu).2)
    intro u hu v hv huv
    obtain ⟨hus,hu'⟩ := mem_erase.mp hu
    obtain ⟨hvs,hv'⟩ := mem_erase.mp hv
    by_contra hne'
    have hat := collision sub (hs u hu') (hs v hv') (hn u hu') huv hne'
    have hf := attach_unique h hat hst
    have huX := mt (erased_inj (sub u (hs u hu')) (sub s (hs s hsu)) hf) hus
    have hvX := mt (erased_inj (sub v (hs v hv')) (sub s (hs s hsu))
      (Eq.trans (show f v = f u from huv.symm) hf)) hvs
    apply hne'
    apply erased_inj (sub u (hs u hu')) (sub v (hs v hv')) huv
    tauto
  rw [card_erase_of_mem hsu] at hsmall
  omega

lemma nested_bound (h : Nested T) (sub : ∀ s ∈ T, s ⊆ V)
    (ne : ∀ s ∈ T, s.Nonempty) : T.card ≤ 2*V.card-1 := by
  induction V using Finset.induction_on generalizing T with
  | empty =>
    have ht : T = ∅ := eq_empty_of_forall_notMem (fun s hs =>
      (ne s hs).ne_empty (subset_empty.mp (sub s hs)))
    simp [ht]
  | @insert x V hx ih =>
    by_cases he : V = ∅
    · subst V
      have ht : T ⊆ {{x}} := by
        intro s hs
        have hs' := sub s hs
        simp only [insert_empty_eq] at hs'
        exact mem_singleton.mpr ((subset_singleton_iff.mp hs').resolve_left (ne s hs).ne_empty)
      simpa using card_le_card ht
    have h' := (card_delete h sub ne x).1
    rw [erase_insert hx] at h'
    have hr := ih (trace_nested h) (by
      intro s hs
      obtain ⟨_,t,_,rfl⟩ := trace_mem.mp hs
      exact inter_subset_right) (fun _ hs => (trace_mem.mp hs).1)
    rw [card_insert_of_notMem hx]
    have : 0 < V.card := card_pos.mpr (ne_empty_iff_nonempty.mp he)
    omega

private lemma binary_delete (h : Binary V a T) (hx : x ∈ V) (hxa : x ≠ a)
    (hcard : 3 ≤ (V.erase x).card) :
    Binary (V.erase x) a (traceOn T (V.erase x)) ∧
    ∃ e, Attaches T (V.erase x) x e := by
  let C := V.erase x
  have ha : a ∈ C := mem_erase.mpr ⟨Ne.symm hxa,h.1⟩
  have sides (s : Finset α) (hs : s ∈ traceOn T C) : s.Nonempty ∧ s ⊆ C ∧ a ∉ s := by
    obtain ⟨hn,t,ht,rfl⟩ := trace_mem.mp hs
    exact ⟨hn, inter_subset_right, fun h' => binary_no h ht (mem_inter.mp h').1⟩
  have top : (C.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem ha]
    change 3 ≤ C.card at hcard
    omega
  have bound := nested_bound (V := C.erase a) (trace_nested (C := C) (binary_nested h))
    (by
      intro s hs z hz
      exact mem_erase.mpr ⟨fun hz' => (sides s hs).2.2 (hz' ▸ hz),(sides s hs).2.1 hz⟩)
    (fun _ hs => (sides _ hs).1)
  rw [card_erase_of_mem ha] at bound
  obtain ⟨hlo,hatt⟩ := card_delete (binary_nested h)
    (fun _ hs => binary_sub h hs) (fun _ hs => binary_nonempty h hs) x
  have he : C.card = V.card - 1 := card_erase_of_mem hx
  have hv := binary_size h
  change 3 ≤ C.card at hcard
  change T.card ≤ (traceOn T C).card + 2 at hlo
  refine ⟨⟨ha,hcard,sides,?_,?_,trace_nested (binary_nested h),?_⟩,hatt ?_⟩
  · intro y hy hy'
    exact trace_mem.mpr ⟨singleton_nonempty _,_,h.2.2.2.1 y (erase_subset x V hy) hy',
      inter_eq_left.mpr (singleton_subset_iff.mpr hy)⟩
  · refine trace_mem.mpr ⟨top,_,h.2.2.2.2.1,?_⟩
    rw [erase_inter,inter_eq_right.mpr (erase_subset x V)]
  · change (traceOn T C).card = 2 * C.card - 3
    have h3 : (traceOn T C).card ≤ 2*C.card - 3 := by
      have hE : 2 * (C.card - 1) - 1 = 2*C.card - 3 := by omega
      rw [hE] at bound
      exact bound
    omega
  · change (traceOn T C).card + 1 < T.card
    omega


lemma binary_restrict (h : Binary V a T) (hC : C ⊆ V) (ha : a ∈ C)
    (hc : 3 ≤ C.card) : Binary C a (traceOn T C) := by
  induction V using Finset.strongInductionOn generalizing T with
  | _ V ih =>
    by_cases h' : V ⊆ C
    · obtain rfl : V = C := Subset.antisymm h' hC
      rwa [trace_id h]
    obtain ⟨x,hx,hxC⟩ := Finset.not_subset.mp h'
    have hCx : C ⊆ V.erase x := fun _ hy =>
      mem_erase.mpr ⟨fun he => hxC (he ▸ hy),hC hy⟩
    have hh := (binary_delete h hx (fun he => hxC (he.symm ▸ ha))
      (hc.trans (card_le_card hCx))).1
    have hh' := ih (V.erase x) (erase_ssubset hx) hh hCx
    rwa [trace_twice hCx] at hh'

lemma attach_exists (h : Binary V a T) (hC : C ⊆ V) (ha : a ∈ C)
    (hc : 3 ≤ C.card) (hx : x ∈ V \ C) : ∃ e, Attaches T C x e := by
  obtain ⟨hxv,hxc⟩ := mem_sdiff.mp hx
  have h' := binary_restrict h (insert_subset hxv hC) (mem_insert_of_mem ha)
    (hc.trans (card_le_card (subset_insert x C)))
  have hh := (binary_delete h' (mem_insert_self x C)
    (fun he => hxc (he.symm ▸ ha)) (by rwa [erase_insert hxc])).2
  rw [erase_insert hxc] at hh
  obtain ⟨e,hn,s,hs,t,ht,hs',ht',hxs,hxt⟩ := hh
  obtain ⟨_,u,hu,rfl⟩ := trace_mem.mp hs
  obtain ⟨_,v,hv,rfl⟩ := trace_mem.mp ht
  rw [inter_assoc,inter_eq_right.mpr (subset_insert x C)] at hs' ht'
  exact ⟨e,hn,u,hu,v,hv,hs',ht',(mem_inter.mp hxs).1,
    fun hxv' => hxt (mem_inter.mpr ⟨hxv',mem_insert_self x C⟩)⟩

end BackboneSplitsProof
