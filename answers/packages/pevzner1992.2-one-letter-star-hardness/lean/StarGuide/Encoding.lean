module

public import StarGuide.Bits
public import StarGuide.Factor

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X J : Type} {t r n : ℕ}

theorem place_inj (e : X ⊕ J ≃ Fin n) : Function.Injective (place e) := by
  intro u v he
  have h := congrArg Fin.val he
  dsimp [place] at h
  apply e.injective
  omega

theorem cross_ne (e : X ⊕ J ≃ Fin n) (x : X) (j : J) :
    place e (.inl x) ≠ place e (.inr j) := by
  intro h
  cases place_inj e h

theorem weight_two (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (v : Vertex t r) :
    (encode P e (some v)).card = 2 := by
  simp [encode, cross_ne]

theorem encode_even (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : Node t r)
    {i : Fin (2 * n)} (hi : i ∈ encode P e x) : ∃ k, i.val = 2 * k := by
  cases x with
  | none => simp [encode] at hi
  | some v =>
    simp [encode] at hi
    rcases hi with rfl|rfl <;> exact ⟨_,rfl⟩

theorem encode_apart (P : Board X J t r) (e : X ⊕ J ≃ Fin n) :
    apart 2 (encode P e) := by
  constructor
  · rintro (_ | v)
    · simp [encode]
    · exact (weight_two P e v).le
  · intro x y i hi j hj h
    obtain ⟨u,hu⟩ := encode_even P e x hi
    obtain ⟨v,hv⟩ := encode_even P e y hj
    omega

theorem pair_inter (e : X ⊕ J ≃ Fin n) (x y : X) (i j : J) :
    ({place e (.inl x),place e (.inr i)} ∩
      {place e (.inl y),place e (.inr j)} : Finset _).card =
      mark (x = y) + mark (i = j) := by
  rw [← filter_mem_eq_inter,card_filter,sum_insert (by simp [cross_ne]),sum_singleton]
  simp [(place_inj e).eq_iff,mark_eq]

theorem encode_common (P : Board X J t r) (e : X ⊕ J ≃ Fin n)
    {v w : Vertex t r} (h : v ≠ w) :
    (encode P e (some v) ∩ encode P e (some w)).card =
      if touch P v w then 1 else 0 := by
  rw [encode,encode,pair_inter]
  by_cases hl : P.left v = P.left w
  · have hr : P.right v ≠ P.right w := fun hh => h (P.simple v w hl hh)
    simp [mark,hl,hr,touch]
  · by_cases hr : P.right v = P.right w <;> simp [mark,hl,hr,touch]

theorem ham_encode (P : Board X J t r) (e : X ⊕ J ≃ Fin n) :
    ham (encode P e) = binaryDistance (lineGraph P) := by
  funext x y
  cases x with
  | none =>
    cases y with
    | none => simp [ham,binaryDistance]
    | some v =>
      rw [ham_formula,weight_two]
      simp [encode,binaryDistance,missing]
  | some v =>
    cases y with
    | none =>
      rw [ham_formula,weight_two]
      simp [encode,binaryDistance,missing]
    | some w =>
      by_cases h : v = w
      · simp [h,ham,binaryDistance]
      · rw [ham_formula,weight_two,weight_two,encode_common P e h]
        by_cases h' : touch P v w
        · have ha : (lineGraph P).adj v w = true := decide_eq_true ⟨h,h'⟩
          simp [binaryDistance,h,missing,ha,h']
        · have ha : (lineGraph P).adj v w = false :=
            decide_eq_false (fun h₁ : v ≠ w ∧ touch P v w => h' h₁.2)
          simp [binaryDistance,h,missing,ha,h']

theorem encode_distinct (P : Board X J t r) (e : X ⊕ J ≃ Fin n) :
    Function.Injective (encode P e) := by
  intro x y he
  by_contra h
  have hz : ham (encode P e) x y = 0 := by simp [ham,he]
  rw [ham_encode, binaryDistance, ite_eq_right h] at hz
  cases x <;> cases y <;> simp [missing] at hz
  split_ifs at hz <;> omega

theorem coordinate_bound {P : Board X J t r} (hb : balanced P) (e : X ⊕ J ≃ Fin n)
    (i : Fin (2 * n)) :
    (selected fun x => i ∈ encode P e x).card ≤ r + 1 := by
  by_cases hi : ∃ z, i = place e z
  · obtain ⟨x|j,rfl⟩ := hi
    · have h : (selected fun u => place e (.inl x) ∈ encode P e u) ⊆
          (fiber P.left x).image some := by
        rintro (_ | v) hv
        · simp [mem_selected,encode] at hv
        · simp [mem_selected,encode,(place_inj e).eq_iff] at hv
          exact mem_image.mpr ⟨v,mem_fiber.mpr hv.symm,rfl⟩
      exact ((card_le_card h).trans card_image_le).trans (hb.1 x).le
    · have h : (selected fun u => place e (.inr j) ∈ encode P e u) ⊆
          (fiber P.right j).image some := by
        rintro (_ | v) hv
        · simp [mem_selected,encode] at hv
        · simp [mem_selected,encode,(place_inj e).eq_iff] at hv
          exact mem_image.mpr ⟨v,mem_fiber.mpr hv.symm,rfl⟩
      exact ((card_le_card h).trans card_image_le).trans ((hb.2.1 j).trans (by omega))
  · have he : (selected fun x => i ∈ encode P e x) = ∅ := by
      ext u
      cases u with
      | none => simp [mem_selected,encode]
      | some v =>
        push Not at hi
        simp [mem_selected,encode,hi]
    simp [he]

end

end StarGuide
