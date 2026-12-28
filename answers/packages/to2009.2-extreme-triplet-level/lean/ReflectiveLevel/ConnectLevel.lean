module

public import ReflectiveLevel.Connect

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {W : Type} {D : W → W → Prop} {σ i j : W}

open Sum

lemma no_cross_ring (E : V → V → Prop) (D : W → W → Prop) (x : V) (σ : W) :
    ¬ Ring (Connect E D x σ) (inl a) (inr i) := by
  rintro ⟨e,p⟩
  simp only [Side,Connect,or_false] at e
  obtain ⟨rfl,rfl⟩ := e
  have prop {z} (t : Path (Skip (Connect E D a i) (inl a) (inr i)) (inl a) z) :
      ∃ w, z = inl w := by
    induction t with
    | refl => exact ⟨_,rfl⟩
    | @tail b c _ d ih =>
      obtain ⟨u,rfl⟩ := ih
      cases c with
      | inl c => exact ⟨c,rfl⟩
      | inr c =>
        have h := d.1
        simp only [Side, Connect,or_false] at h
        exact (d.2 (.inl ⟨congrArg inl h.1,congrArg inr h.2⟩)).elim
  obtain ⟨_,eq⟩ := prop p
  contradiction

lemma ring_ll (e : Ring (Connect E D x σ) (inl a) (inl b)) : Ring E a b := by
  let f : V ⊕ W → V := Sum.elim id (fun _ => x)
  refine ⟨e.1,path_map (f:=f) ?_ e.2⟩
  rintro (u|u) (v|v) h
  · exact .single ⟨h.1,fun q => h.2 (q.imp
      (fun t => ⟨congrArg inl t.1,congrArg inl t.2⟩)
      (fun t => ⟨congrArg inl t.1,congrArg inl t.2⟩))⟩
  · have r := h.1
    simp only [Side,Connect,or_false] at r
    exact r.1.symm ▸ (.refl : Path (Skip E a b) x x)
  · have r := h.1
    simp only [Side,Connect,false_or] at r
    change Path (Skip E a b) x v
    rw [r.1]
  exact .refl

lemma ring_rr (e : Ring (Connect E D x σ) (inr i) (inr j)) : Ring D i j := by
  let f : V ⊕ W → W := Sum.elim (fun _ => σ) id
  refine ⟨e.1,path_map (f:=f) ?_ e.2⟩
  rintro (u|u) (v|v) h
  · exact .refl
  · have r := h.1
    simp only [Side,Connect,or_false] at r
    change Path (Skip D i j) σ v
    rw [r.2]
  · have r := h.1
    simp only [Side,Connect,false_or] at r
    change Path (Skip D i j) u σ
    rw [r.2]
  exact .single ⟨h.1,fun q => h.2 (q.imp
    (fun t => ⟨congrArg inr t.1,congrArg inr t.2⟩)
    (fun t => ⟨congrArg inr t.1,congrArg inr t.2⟩))⟩

lemma ring_path_left {z} (p : Path (Ring (Connect E D x σ)) (inl u) z) :
    ∃ v, z = inl v ∧ Path (Ring E) u v := by
  induction p with
  | refl => exact ⟨_,rfl,.refl⟩
  | @tail b c _ e ih =>
    obtain ⟨a,rfl,t⟩ := ih
    cases c with
    | inl v => exact ⟨v,rfl,.tail t (ring_ll e)⟩
    | inr v => exact (no_cross_ring _ _ _ _ e).elim

lemma ring_path_right {z} (p : Path (Ring (Connect E D x σ)) (inr i) z) :
    ∃ v, z = inr v ∧ Path (Ring D) i v := by
  induction p with
  | refl => exact ⟨_,rfl,.refl⟩
  | @tail b c _ e ih =>
    obtain ⟨a,rfl,t⟩ := ih
    cases c with
    | inr v => exact ⟨v,rfl,.tail t (ring_rr e)⟩
    | inl v => exact (no_cross_ring _ _ _ _ (ring_flip e)).elim

variable [Fintype V] [Fintype W]

lemma cap_connect (d : Frame D σ) (g : Cap E k) (h : Cap D k) :
    Cap (Connect E D x σ) k := by
  classical
  rintro (u|i)
  · refine le_trans (card_le_card ?_) (le_trans (card_image_le (f:=inl)) (g u))
    intro v t
    obtain ⟨j,p⟩ := mem_region.mp t
    obtain ⟨a,rfl,q⟩ := ring_path_left p
    exact mem_image.mpr ⟨a,mem_region.mpr ⟨(left_join _).mp j,q⟩,rfl⟩
  refine le_trans (card_le_card ?_) (le_trans (card_image_le (f:=inr)) (h i))
  intro v t
  obtain ⟨j,p⟩ := mem_region.mp t
  obtain ⟨a,rfl,q⟩ := ring_path_right p
  exact mem_image.mpr ⟨a,mem_region.mpr ⟨(right_join d _).mp j,q⟩,rfl⟩

lemma mass_connect (d : Frame D σ) :
    mass (Connect E D x σ) ≤ mass E + mass D := by
  classical
  refine le_trans (card_le_card (t:=(joins E).image inl ∪ (joins D).image inr) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rintro (u|v) e
  · exact mem_union_left _ (mem_image.mpr ⟨u,mem_joins.mpr ((left_join u).mp
      (mem_joins.mp e)),rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨v,mem_joins.mpr ((right_join d v).mp
    (mem_joins.mp e)),rfl⟩)

end ReflectiveLevel
