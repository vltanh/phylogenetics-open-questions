module

public import StarGuide.Padding

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X J : Type} {t r : ℕ}

theorem partition_factor [Fintype X] {G : Graph t r} (hr : 0 < r)
    (rows : X → Finset (Vertex t r)) (hsize : ∀ x, (rows x).card = r)
    (hu : ∀ v, ∃! x, v ∈ rows x)
    (hc : ∀ x, ∀ u ∈ rows x, ∀ v ∈ rows x, u ≠ v → G.adj u v = true) :
    HasCliqueFactor G := by
  let e (x : X) : Fin r ≃ ↥(rows x) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hsize x))).symm
  let f : X × Fin r → Vertex t r := fun xi => (e xi.1 xi.2).val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩ h
      change (e x i).val = (e y j).val at h
      have hxy : x = y := (hu _).unique (e x i).property (h.symm ▸ (e y j).property)
      subst y
      exact congrArg (Prod.mk x) ((e x).injective (Subtype.ext h))
    · intro v
      obtain ⟨x,hx,_⟩ := hu v
      refine ⟨(x,(e x).symm ⟨v,hx⟩), ?_⟩
      simp [f]
  let g := Equiv.ofBijective f hf
  have hn := Fintype.card_congr g
  simp only [Fintype.card_prod, Fintype.card_fin] at hn
  let l := (Fintype.equivFinOfCardEq (Nat.eq_of_mul_eq_mul_right hr hn)).symm
  let s := (Equiv.prodCongr l (Equiv.refl (Fin r))).trans g
  refine ⟨s, fun b i j hij => hc (l b) _ (e _ i).property _ (e _ j).property ?_⟩
  intro he
  exact hij ((e (l b)).injective (Subtype.ext he))

theorem owner_count (s : Equiv.Perm (Vertex t r)) (b : Fin t) :
    (fiber (owner s) b).card = r := by
  suffices h : (univ : Finset (Fin r)).card = (fiber (owner s) b).card by
    simpa using h.symm
  refine card_bij (fun i _ => s (b,i)) ?_ ?_ ?_
  · simp [mem_fiber, owner]
  · intro i _ j _ he
    exact congrArg Prod.snd (s.injective he)
  · intro v hv
    have h : (s.symm v).1 = b := (mem_fiber (f := owner s)).mp hv
    exact ⟨(s.symm v).2, mem_univ _, by rw [← h,Prod.mk.eta,s.apply_symm_apply]⟩

theorem factor_touch {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hc : IsCliquePartition (lineGraph P) s) (b : Fin t)
    {u v : Vertex t r} (hu : u ∈ fiber (owner s) b) (hv : v ∈ fiber (owner s) b) :
    touch P u v := by
  have h : (s.symm u).1 = b := (mem_fiber (f := owner s)).mp hu
  have k : (s.symm v).1 = b := (mem_fiber (f := owner s)).mp hv
  have h₁ : s (b, (s.symm u).2) = u := by rw [← h, Prod.mk.eta,s.apply_symm_apply]
  have h₂ : s (b, (s.symm v).2) = v := by rw [← k, Prod.mk.eta,s.apply_symm_apply]
  by_cases he : (s.symm u).2 = (s.symm v).2
  · rw [he,h₂] at h₁
    rw [h₁]
    exact Or.inl rfl
  · have ha := hc b _ _ he
    rw [h₁,h₂] at ha
    exact (of_decide_eq_true ha).2

theorem star_block {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hc : IsCliquePartition (lineGraph P) s) (v : Vertex t r) :
    fiber (owner s) (owner s v) ⊆ fiber P.left (P.left v) ∨
      fiber (owner s) (owner s v) ⊆ fiber P.right (P.right v) := by
  have hv : v ∈ fiber (owner s) (owner s v) := mem_fiber.mpr rfl
  by_cases hl : ∀ u ∈ fiber (owner s) (owner s v), P.left u = P.left v
  · exact Or.inl (fun u hu => mem_fiber.mpr (hl u hu))
  push Not at hl
  obtain ⟨u,hu,hne⟩ := hl
  have he := (factor_touch hc _ hu hv).resolve_left hne
  refine Or.inr fun w hw => mem_fiber.mpr ?_
  rcases factor_touch hc _ hw hv with h|h
  · have h' := (factor_touch hc _ hw hu).resolve_left (fun q => hne (q.symm.trans h))
    exact h'.trans he
  · exact h

theorem left_reservation {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hb : balanced P) (hr : 3 ≤ r) (hc : IsCliquePartition (lineGraph P) s) (x : X) :
    ∃ b, fiber (owner s) b ⊆ fiber P.left x ∧
      (fiber P.left x \ fiber (owner s) b).card = 1 := by
  obtain ⟨v,hv,hm⟩ := hb.2.2 x
  have h : fiber (owner s) (owner s v) ⊆ fiber P.left x := by
    rw [← hv]
    apply (star_block hc v).resolve_right
    intro hsub
    have hh := (card_le_card hsub).trans hm
    rw [owner_count] at hh
    omega
  refine ⟨owner s v, h, ?_⟩
  rw [card_sdiff_of_subset h, hb.1 x, owner_count]
  omega

theorem residual_iff {P : Board X J t r} {s : Equiv.Perm (Vertex t r)}
    (hb : balanced P) (hr : 3 ≤ r) (hc : IsCliquePartition (lineGraph P) s)
    {x : X} {b : Fin t} (hl : fiber (owner s) b ⊆ fiber P.left x)
    (hres : (fiber P.left x \ fiber (owner s) b).card = 1)
    {v : Vertex t r} (hv : P.left v = x) :
    wholeRight P s (P.right v) ↔ v ∉ fiber (owner s) b := by
  constructor
  · rintro ⟨c,he⟩ h
    have hw : v ∈ fiber (owner s) c := by rw [he]; exact mem_fiber.mpr rfl
    have hc' : c = b := (mem_fiber.mp hw).symm.trans (mem_fiber.mp h)
    subst c
    have hone : (fiber (owner s) b).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu w hw
      apply P.simple u w
      · exact (mem_fiber.mp (hl hu)).trans (mem_fiber.mp (hl hw)).symm
      · rw [he] at hu hw
        exact (mem_fiber.mp hu).trans (mem_fiber.mp hw).symm
    rw [owner_count] at hone
    omega
  · intro h
    refine ⟨owner s v, eq_of_subset_of_card_le ?_ ?_⟩
    · apply (star_block hc v).resolve_left
      intro hsub
      rw [hv] at hsub
      have hh : fiber (owner s) (owner s v) ⊆ fiber P.left x \ fiber (owner s) b := by
        intro w hw
        refine mem_sdiff.mpr ⟨hsub hw,fun he => h (mem_fiber.mpr ?_)⟩
        exact (mem_fiber.mp hw).symm.trans (mem_fiber.mp he)
      have hsize := card_le_card hh
      rw [owner_count, hres] at hsize
      omega
    · rw [owner_count]
      exact hb.2.1 _

theorem right_of_factor {P : Board X J t r} (hb : balanced P)
    (hr : 3 ≤ r) (hf : HasCliqueFactor (lineGraph P)) : rightCover P := by
  obtain ⟨s,hc⟩ := hf
  refine ⟨wholeRight P s, ?_, fun x => ?_⟩
  · rintro j ⟨b,h⟩
    rw [← h, owner_count]
  · obtain ⟨b,hl,hres⟩ := left_reservation hb hr hc x
    obtain ⟨v,hv⟩ := card_eq_one.mp hres
    have hh : v ∈ fiber P.left x \ fiber (owner s) b := by simp [hv]
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hh
    have he := mem_fiber.mp hx
    refine ⟨v, ⟨he,(residual_iff hb hr hc hl hres he).mpr hn⟩, ?_⟩
    rintro w ⟨hw,ht⟩
    have hm := mem_sdiff.mpr ⟨mem_fiber.mpr hw,(residual_iff hb hr hc hl hres hw).mp ht⟩
    simpa [hv] using hm

theorem row_count {P : Board X J t r} (hb : balanced P) {take : J → Prop}
    (hs : ∀ j, take j → (fiber P.right j).card = r)
    (hu : ∀ x, ∃! v, P.left v = x ∧ take (P.right v))
    (z : X ⊕ {j // take j}) : (rowsFor P take z).card = r := by
  rcases z with x | ⟨j,hj⟩
  · obtain ⟨v, ⟨hv, ht⟩, hm⟩ := hu x
    have h : rowsFor P take (.inl x) = fiber P.left x \ {v} := by
      ext w
      simp only [rowsFor, mem_selected, mem_sdiff, mem_fiber, mem_singleton]
      exact ⟨fun h => ⟨h.1, fun he => h.2 (he.symm ▸ ht)⟩,
        fun h => ⟨h.1,fun he => h.2 (hm w ⟨h.1,he⟩)⟩⟩
    rw [h, card_sdiff_of_subset (singleton_subset_iff.mpr (mem_fiber.mpr hv)),
      hb.1, card_singleton]
    omega
  · exact hs j hj

theorem row_unique (P : Board X J t r) (take : J → Prop) (v : Vertex t r) :
    ∃! z, v ∈ rowsFor P take z := by
  by_cases h : take (P.right v)
  · refine ⟨.inr ⟨P.right v,h⟩, mem_fiber.mpr rfl, ?_⟩
    rintro (x | ⟨j,hj⟩) he
    · simp [rowsFor, mem_selected, h] at he
    · have hjv : P.right v = j := mem_fiber.mp he
      exact congrArg Sum.inr (Subtype.ext hjv.symm)
  · refine ⟨.inl (P.left v), ?_, ?_⟩
    · simp [rowsFor, mem_selected, h]
    · rintro (x | ⟨j,hj⟩) he
      · simp [rowsFor, mem_selected, h] at he
        exact congrArg Sum.inl he.symm
      · have hjv : P.right v = j := mem_fiber.mp he
        exact False.elim (h (hjv.symm ▸ hj))

theorem line_factor_iff [Fintype X] [Fintype J] {P : Board X J t r}
    (hb : balanced P) (hr : 3 ≤ r) : HasCliqueFactor (lineGraph P) ↔ rightCover P := by
  refine ⟨right_of_factor hb hr, ?_⟩
  rintro ⟨take, hs, hu⟩
  refine partition_factor (by omega) (rowsFor P take) (row_count hb hs hu)
    (row_unique P take) ?_
  intro z u hu v hv hne
  apply decide_eq_true
  refine ⟨hne, ?_⟩
  rcases z with x|j
  · simp only [rowsFor, mem_selected] at hu hv
    exact Or.inl (hu.1.trans hv.1.symm)
  · simp only [rowsFor, mem_fiber] at hu hv
    exact Or.inr (hu.trans hv.symm)

theorem many_misses {P : Board X J t r} (hb : balanced P)
    (u : Vertex t r) : t * r ≤ (misses (lineGraph P) u).card + 2 * r := by
  let l := fiber P.left (P.left u)
  let q := fiber P.right (P.right u)
  have he : misses (lineGraph P) u = (l ∪ q)ᶜ := by
    ext v
    simp only [misses, mem_selected, lineGraph, mem_compl, mem_union, l, q, mem_fiber]
    rw [decide_eq_false_iff_not]
    unfold touch
    by_cases h : u = v
    · simp [h]
    · simp [h, eq_comm (a := P.left v), eq_comm (a := P.right v)]
  have hu : 0 < (l ∩ q).card :=
    card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_fiber.mpr rfl,mem_fiber.mpr rfl⟩⟩
  have hl : l.card = r + 1 := hb.1 _
  have hq : q.card ≤ r := hb.2.1 _
  have h := card_union_add_card_inter l q
  rw [he, card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

theorem line_sparse {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) :
    sparse (lineGraph P) := by
  intro u
  have h := many_misses hb u
  have hm := Nat.mul_le_mul_right r ht
  omega

end

end StarGuide
