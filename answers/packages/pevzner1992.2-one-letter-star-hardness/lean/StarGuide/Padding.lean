module

public import StarGuide.Structures

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X J : Type} {r : ℕ}

theorem mem_selected [Fintype X] {f : X → Prop} {x : X} :
    x ∈ selected f ↔ f x := by
  simp [selected]

theorem mem_fiber [Fintype X] {f : X → J} {x : X} {j : J} :
    x ∈ fiber f j ↔ f x = j := by
  exact mem_selected

theorem pad_iff (a : X → J → Prop) (hr : 3 ≤ r) :
    exactCover (pad r a) ↔ exactCover a := by
  constructor
  · rintro ⟨take, h⟩
    let i : Fin r := ⟨0, by omega⟩
    refine ⟨fun j => take (.inl (i, j)), fun x => ?_⟩
    obtain ⟨⟨k, j⟩ | d, ⟨h₁, h₂⟩, hu⟩ := h (i, .inl x)
    · obtain ⟨rfl, hx⟩ := (show i = k ∧ a x j from h₂)
      refine ⟨j, ⟨h₁, hx⟩, fun l hl => ?_⟩
      exact congrArg Prod.snd (Sum.inl.inj (hu (.inl (i,l)) ⟨hl.1, rfl, hl.2⟩))
    · exact False.elim h₂
  · rintro ⟨take, h⟩
    refine ⟨Sum.elim (fun ij => take ij.2) (fun d => ¬take d.1), ?_⟩
    rintro ⟨i,x | ⟨j,d⟩⟩
    · obtain ⟨j, hj, hu⟩ := h x
      refine ⟨.inl (i,j), ⟨hj.1, rfl, hj.2⟩, ?_⟩
      rintro (⟨k,l⟩ | u) ⟨ht, he⟩
      · change i = k ∧ a x l at he
        rw [← he.1, hu l ⟨ht, he.2⟩]
      · exact False.elim he
    · by_cases hj : take j
      · refine ⟨.inl (i,j), ⟨hj, rfl, rfl⟩, ?_⟩
        rintro (⟨k,l⟩ | u) ⟨ht, he⟩
        · change i = k ∧ j = l at he
          rw [← he.1, ← he.2]
        · change (j,d) = u at he
          subst u
          exact False.elim (ht hj)
      · refine ⟨.inr (j,d), ⟨hj, rfl⟩, ?_⟩
        rintro (⟨k,l⟩ | u) ⟨ht, he⟩
        · change i = k ∧ j = l at he
          exact False.elim (hj (he.2.symm ▸ (show take l from ht)))
        · exact congrArg Sum.inr (show u = (j,d) from Eq.symm he)

theorem count_eq [Fintype X] (p : X → Prop) :
    (selected p).card = ∑ x, mark (p x) := by
  exact card_filter p univ

theorem count_and (p q : Prop) :
    mark (p ∧ q) = mark p * mark q := by
  unfold mark
  split_ifs <;> simp_all

theorem mark_eq [DecidableEq X] (x y : X) :
    mark (x = y) = if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [mark, h]

theorem mark_false :
    mark False = 0 := by
  simp [mark]

theorem pad_uniform [Fintype X] [Fintype J] {a : X → J → Prop} (ha : regularTriples a)
    (hr : 3 ≤ r) : uniformCover r (pad r a) := by
  constructor
  · rintro (⟨i,j⟩ | ⟨j,d⟩)
    · have h := ha.1 j
      rw [count_eq] at h ⊢
      simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
      simp [pad, count_and, mark_eq, sum_add_distrib, h]
      omega
    · rw [count_eq]
      simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
      simp [pad, Prod.mk.injEq, count_and, mark_eq, mark_false]
  · rintro ⟨i,x | ⟨j,d⟩⟩
    · have h := ha.2 x
      rw [count_eq] at h ⊢
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [pad, count_and, mark_eq, mark_false, h]
    · rw [count_eq]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [pad, Prod.mk.injEq, count_and, mark_eq]

theorem prefix_count {k n : ℕ} (h : k ≤ n) :
    (∑ i : Fin n, mark (i.val < k)) = k := by
  rw [← count_eq]
  suffices hcard : (selected fun i : Fin n => i.val < k).card = (univ : Finset (Fin k)).card by
    simpa using hcard
  refine card_bij' (fun i hi => ⟨i.val, by simpa [mem_selected] using hi⟩)
    (fun j _ => ⟨j.val, j.isLt.trans_le h⟩) (fun _ _ => mem_univ _) ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
  intro j _
  simp [mem_selected]

theorem extended_left [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (hr : 3 ≤ r) (x : X) :
    (selected (extend r a x)).card = r + 1 := by
  have h := prefix_count (Nat.sub_le (r + 1) (selected (a x)).card)
  have hx := ha.2 x
  rw [count_eq (a x)] at h hx
  rw [count_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [extend, count_and, mark_eq, count_eq, h]
  omega

theorem extended_right [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (j : J) :
    (selected fun x => extend r a x (.inl j)).card = r := by
  exact ha.1 j

theorem extended_private [Fintype X] [Fintype J] (a : X → J → Prop)
    (y : X) (i : Fin (r + 1)) :
    (selected fun x => extend r a x (.inr (y,i))).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx z hz
  exact (mem_selected.mp hx).1.trans (mem_selected.mp hz).1.symm

theorem represent_exists [Fintype X] [Fintype J] {b : X → J → Prop}
    (ha : ∀ x, (selected (b x)).card = r + 1) {t : ℕ}
    (ht : t * r = Fintype.card X * (r + 1)) :
    ∃ P : Board X J t r, represents P b := by
  let Y := Σ x, ↥(selected (b x))
  have hn : Fintype.card (Vertex t r) = Fintype.card Y := by
    simp [Y, Fintype.card_sigma, ha, ht]
  let e : Vertex t r ≃ Y := Fintype.equivOfCardEq hn
  let P : Board X J t r :=
    ⟨fun v => (e v).1, fun v => (e v).2.val, by
      intro v w hx hy
      apply e.injective
      revert hx hy
      generalize e v = V
      generalize e w = W
      rcases V with ⟨x,i⟩
      rcases W with ⟨y,j⟩
      change x = y → i.val = j.val → _
      rintro rfl hij
      rw [Subtype.ext hij]⟩
  refine ⟨P, fun x j => ?_⟩
  constructor
  · intro h
    refine ⟨e.symm ⟨x, j, mem_selected.mpr h⟩, ?_⟩
    dsimp only [P]
    rw [e.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  · rintro ⟨v, rfl, rfl⟩
    exact mem_selected.mp (e v).2.property

variable {t : ℕ}

theorem left_count [Fintype J] {b : X → J → Prop} {P : Board X J t r}
    (hb : represents P b) (x : X) :
    (fiber P.left x).card = (selected (b x)).card := by
  refine card_bij (fun v _ => P.right v) ?_ ?_ ?_
  · intro v hv
    exact mem_selected.mpr ((hb _ _).mpr ⟨v,mem_fiber.mp hv,rfl⟩)
  · intro v hv w hw h
    exact P.simple v w ((mem_fiber.mp hv).trans (mem_fiber.mp hw).symm) h
  · intro j hj
    obtain ⟨v,hv,hj⟩ := (hb x j).mp (mem_selected.mp hj)
    exact ⟨v,mem_fiber.mpr hv,hj⟩

theorem right_count [Fintype X] {b : X → J → Prop} {P : Board X J t r}
    (hb : represents P b) (j : J) :
    (fiber P.right j).card = (selected fun x => b x j).card := by
  refine card_bij (fun v _ => P.left v) ?_ ?_ ?_
  · intro v hv
    rw [mem_selected]
    exact (hb _ _).mpr ⟨v,rfl,mem_fiber.mp hv⟩
  · intro v hv w hw h
    exact P.simple v w h ((mem_fiber.mp hv).trans (mem_fiber.mp hw).symm)
  · intro x hx
    rw [mem_selected] at hx
    obtain ⟨v,hv,hj⟩ := (hb x j).mp hx
    exact ⟨v,mem_fiber.mpr hj,hv⟩

theorem extended_balanced [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (hr : 3 ≤ r) {P : Board X (Ends r X J) t r}
    (hb : represents P (extend r a)) : balanced P := by
  refine ⟨fun x => (left_count hb x).trans (extended_left ha hr x), ?_, ?_⟩
  · rintro (j | ⟨y,i⟩)
    · rw [right_count hb, extended_right ha]
    · rw [right_count hb]
      exact (extended_private a y i).trans (by omega)
  · intro x
    have hx := ha.2 x
    have he : extend r a x (.inr (x,0)) := by
      simp [extend]
      omega
    obtain ⟨v, hv, hj⟩ := (hb _ _).mp he
    refine ⟨v, hv, ?_⟩
    rw [hj, right_count hb]
    exact extended_private a x 0

theorem extended_cover_iff [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : uniformCover r a) (hr : 3 ≤ r) {P : Board X (Ends r X J) t r}
    (hb : represents P (extend r a)) : rightCover P ↔ exactCover a := by
  constructor
  · rintro ⟨take, hsize, hu⟩
    refine ⟨fun j => take (.inl j), fun x => ?_⟩
    obtain ⟨v, ⟨hv,ht⟩, hm⟩ := hu x
    cases he : P.right v with
    | inl j =>
      refine ⟨j, ⟨by rw [he] at ht; exact ht, (hb x (.inl j)).mpr ⟨v,hv,he⟩⟩, ?_⟩
      rintro l ⟨hl,hx⟩
      obtain ⟨w,hw,hh⟩ := (hb x (.inl l)).mp hx
      have h := hm w ⟨hw, by rw [hh]; exact hl⟩
      exact Sum.inl.inj (hh.symm.trans ((congrArg P.right h).trans he))
    | inr d =>
      obtain ⟨y,i⟩ := d
      have h := hsize _ ht
      rw [he, right_count hb] at h
      have hsmall := extended_private a y i
      omega
  · rintro ⟨take, h⟩
    refine ⟨Sum.elim take (fun _ => False), ?_, ?_⟩
    · rintro (j | d) hj
      · exact (right_count hb _).trans (extended_right ha j)
      · exact False.elim hj
    · intro x
      obtain ⟨j, ⟨hj,hx⟩, hu⟩ := h x
      obtain ⟨v,hv,he⟩ := (hb x (.inl j)).mp hx
      refine ⟨v, ⟨hv, by rw [he]; exact hj⟩, ?_⟩
      rintro w ⟨hw, ht⟩
      refine P.simple w v (hw.trans hv.symm) ?_
      rw [he]
      cases hh : P.right w with
      | inl l =>
        rw [hh] at ht
        exact congrArg Sum.inl (hu l ⟨ht,(hb x (.inl l)).mpr ⟨w,hw,hh⟩⟩)
      | inr d =>
        rw [hh] at ht
        exact False.elim ht

end

end StarGuide
