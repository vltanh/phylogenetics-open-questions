module

public import AllLevelsAPX.Simple

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {k s g t z i v m : ℕ} {D : Digraph} {a : Triple}

theorem slot_ceiling (k s : ℕ) :
    (atSlot k s).card ≤ 3*(markerSides k).length^2 := by
  let U := (range (markerSides k).length) ×ˢ range (markerSides k).length
  let A := U.image (fun h => (s,h.1,h.2))
  let B := U.image (fun h => (h.1,s,h.2))
  let C := U.image (fun h => (h.1,h.2,s))
  have sub : atSlot k s ⊆ A ∪ B ∪ C := by
    intro p hp
    obtain ⟨q,h⟩ := mem_filter.mp hp
    obtain ⟨lo,mid,up,_⟩ := marker_profile q
    rcases h with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨(p.2.1,p.2.2),mem_product.mpr ⟨mem_range.mpr mid,mem_range.mpr up⟩,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(p.1,p.2.2),mem_product.mpr ⟨mem_range.mpr lo,mem_range.mpr up⟩,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr
        ⟨(p.1,p.2.1),mem_product.mpr ⟨mem_range.mpr lo,mem_range.mpr mid⟩,rfl⟩)
  have ab : A.card ≤ U.card := card_image_le
  have bb : B.card ≤ U.card := card_image_le
  have cb : C.card ≤ U.card := card_image_le
  have total := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le A B
  have sq : U.card = (markerSides k).length^2 := by simp [U,pow_two]
  omega

theorem occurrence_order (k Δ : ℕ) :
    frequency k Δ ≤ max Δ 2 * (3*(markerSides k).length^2 + 1) := by
  have upper : busiest k ≤ 3*(markerSides k).length^2 := Finset.sup_le (fun v _ => slot_ceiling k v)
  apply max_le
  · exact Nat.mul_le_mul (le_max_left ..) (Nat.add_le_add_right (slot_ceiling _ _) _)
  · apply (min_le_right _ _).trans
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right Δ 2))
    omega

theorem guard_origin (p : a ∈ guards k g (masterX i) (vertex z)) (ht : touches a t) :
    ∃ b ∈ atSlot k (slot k t), rename b (stamp k g (masterX i) (vertex z)) = a ∧
      stamp k g (masterX i) (vertex z) (slot k t) = t := by
  rw [guard_image] at p
  obtain ⟨b,hb,rfl⟩ := mem_image.mp p
  have same := slot_stamp g (masterX_slot k i) (vertex_slot k z)
  refine ⟨b,mem_filter.mpr ⟨hb,?_⟩,rfl,?_⟩
  · simp only [rename,touches_query] at ht
    rcases ht with rfl|rfl|rfl <;> simp [same,touches]
  · simp only [rename,touches_query] at ht
    rcases ht with rfl|rfl|rfl <;> rw [same]

theorem guard_frequency (k g i z t : ℕ) :
    ((guards k g (masterX i) (vertex z)).filter (fun a => touches a t)).card ≤ busiest k := by
  let map := fun a => rename a (stamp k g (masterX i) (vertex z))
  let F := atSlot k (slot k t)
  have sub : (guards k g (masterX i) (vertex z)).filter (fun a => touches a t) ⊆ F.image map := by
    intro a h
    obtain ⟨b,hb,eq,_⟩ := guard_origin (mem_filter.mp h).1 (mem_filter.mp h).2
    exact mem_image.mpr ⟨b,hb,eq⟩
  apply ((card_le_card sub).trans card_image_le).trans
  by_cases bound : slot k t < (markerSides k).length
  · exact le_sup (f := fun i => (atSlot k i).card) (mem_range.mpr bound)
  have zero : F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a h
    obtain ⟨l,m,r,_⟩ := marker_profile (mem_filter.mp h).1
    have p := (mem_filter.mp h).2
    unfold touches at p
    omega
  rw [zero,card_empty];exact Nat.zero_le _

theorem bound_private (k : ℕ) (D : Digraph) (ok : D.valid)
    (nv : ∀ v, t ≠ vertex v) :
    occurrence (direct k D) t ≤ min (packetSize k false+1) (2*busiest k+1) := by
  refine le_min (cell_bound_other k false ok nv) ?_
  let U := (range D.A.length).filter fun i => ∃ a ∈ cell k D false true i, touches a t
  have small : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,p,q⟩ := (mem_filter.mp hi).2
    obtain ⟨b,r,s⟩ := (mem_filter.mp hj).2
    exact unique_cell nv p q r s
  apply le_trans _ ((Nat.mul_le_mul_right (2*busiest k+1) small).trans (one_mul _).le)
  let F := fun i => (cell k D false true i).filter (fun a => touches a t)
  apply occurrence_cover F
  · intro a ha ht
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    exact ⟨i,mem_filter.mpr ⟨hi,a,h,ht⟩,mem_filter.mpr ⟨h,ht⟩⟩
  · intro i _
    let G := fun v => (guards k i (masterX i) (vertex v)).filter (fun a => touches a t)
    let u := (arcAt D.A i).1
    let v := (arcAt D.A i).2
    have sub : F i ⊆ insert (data D true i) (G u ∪ G v) := by
      intro a ha
      obtain ⟨hit,ht⟩ := mem_filter.mp ha
      rcases mem_insert.mp hit with rfl|h
      · exact mem_insert_self ..
      apply mem_insert_of_mem
      rcases mem_union.mp h with l|r
      · exact mem_union_left _ (mem_filter.mpr ⟨l,ht⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨r,ht⟩)
    apply ((card_le_card sub).trans (card_insert_le ..)).trans
    have a : (G u).card ≤ busiest k := guard_frequency ..
    have b : (G v).card ≤ busiest k := guard_frequency ..
    have := card_union_le (G u) (G v)
    omega

theorem bound_endpoint (hk : 1 ≤ k) (D : Digraph) (v : ℕ) :
    occurrence (direct k D) (vertex v) ≤ sourceDegree D v * ((atSlot k (slotZ k)).card+1) := by
  change _ ≤ incident D.A v * _
  rw [← incident_card]
  let imageAt := fun i => (atSlot k (slotZ k)).image
    (fun a => rename a (stamp k i (masterX i) (vertex v)))
  apply occurrence_cover (fun i => insert (data D true i) (imageAt i))
  · intro a ha ht
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,?_⟩
    · have := cell_touches h ht
      simp only [vertex,masterX,masterZ,privateTaxon] at this
      rcases this with h|h|h|h|⟨_,h⟩ <;> omega
    · rcases mem_insert.mp h with rfl|p
      · exact mem_insert_self ..
      apply mem_insert_of_mem
      have inGroup (z : ℕ) (h : a ∈ guards k i (masterX i) (vertex z)) : a ∈ imageAt i := by
        obtain ⟨b,hb,eq,id⟩ := guard_origin h ht
        rw [vertex_slot] at hb id
        have ne := (slots hk).2.2.2.2.2.symm
        simp only [stamp,ite_eq_right ne,↓reduceIte] at id
        rw [id] at eq
        exact mem_image.mpr ⟨b,hb,eq⟩
      exact (mem_union.mp p).elim (inGroup _) (inGroup _)
  · exact fun i _ => (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)

theorem frequency_bound (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (direct k D) t ≤ frequency k Δ := by
  by_cases h : ∃ v, t = vertex v
  · obtain ⟨v,rfl⟩ := h
    exact ((bound_endpoint hk D v).trans (Nat.mul_le_mul_right _ (deg v))).trans (le_max_left ..)
  · push Not at h
    exact (bound_private k D ok h).trans (le_max_right ..)

end AllLevelsAPX
