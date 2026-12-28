module

public import TreeThresholds.DiagramDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {i : Input X} {p q : Label X} {μ : Profile X}

lemma supported_single (i : Input X) (x : X) : Support i (single x) := .inl ⟨x,rfl⟩

lemma supported_pair (k : Listed i p q) : Support i p ∧ Support i q :=
  ⟨.inr ⟨q,.inl k⟩,.inr ⟨p,.inr k⟩⟩

lemma tests_transfer {r s : Label X → Label X → Prop}
    (k : ∀ p q, Support i p → Support i q → (r p q ↔ s p q))
    (t : Tests i r) : Tests i s := by
  refine ⟨?_,?_,?_⟩
  · intro p q a
    obtain ⟨hp,hq⟩ := supported_pair (i:=i) (p:=p) (q:=q) (.inl a)
    rw [←k p q hp hq,←k q p hq hp]
    exact t.1 p q a
  · intro p q a
    obtain ⟨hp,hq⟩ := supported_pair (i:=i) (p:=p) (q:=q) (.inr (.inl a))
    rw [←k p q hp hq,←k q p hq hp]
    exact t.2.1 p q a
  · intro p q a
    obtain ⟨hp,hq⟩ := supported_pair (i:=i) (p:=p) (q:=q) (.inr (.inr a))
    rw [←k p q hp hq,←k q p hq hp]
    exact t.2.2 p q a

lemma plus_supported (k : Plus i p q) : Support i p ∧ Support i q := by
  induction k with
  | seed h => exact supported_pair (.inl h)
  | refl h => exact ⟨h,h⟩
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩
  | cross h _ _ _ ih _ => exact ⟨h,ih.2⟩

lemma plus_sub (h : Admissible i μ) (k : Plus i p q) : μ p ⊆ μ q := by
  induction k with
  | seed r => exact (h.tests.1 _ _ r).1
  | refl _ => exact Subset.rfl
  | trans _ _ ih jh => exact ih.trans jh
  | cross hp hv u v ih jh =>
    obtain ⟨hu,hq⟩ := plus_supported u
    refine h.closed _ hq _ hp ?_
    exact hv.trans (union_subset ((h.endpoints _ hu).trans ih)
      ((h.endpoints _ (plus_supported v).1).trans jh))

omit [DecidableEq X] in
lemma only_single {x : X} (k : p.val ⊆ {x}) : p = single x := by
  apply Subtype.ext
  have hh : ({x} : Finset X).card ≤ p.val.card := by
    rw [card_singleton]
    exact p.property.1
  exact eq_of_subset_of_card_le k hh

/-- `lem:core` Supported closure extends the singleton and strict-return tests. -/
theorem residual_tests (i : Input X) (μ : Profile X) (h : Admissible i μ) :
    Residual i := by
  refine ⟨?_,?_,?_⟩
  · intro p x r
    have k := plus_sub h (.seed r)
    rw [h.leaves] at k
    exact only_single ((h.endpoints p (plus_supported (.seed r)).1).trans k)
  · intro p q r hn k
    exact hn (((h.tests.1 _ _ r).2).mp (plus_sub h k))
  intro p q r
  have t := h.tests.2.1 _ _ r
  exact ⟨fun k => t.1 (plus_sub h k),fun k => t.2 (plus_sub h k)⟩

lemma single_below (hp : Support i p) (x : X) (hx : x ∈ p.val) :
    Plus i (single x) p :=
  .cross (supported_single _ _) (singleton_subset_iff.mpr (mem_union_left _ hx))
    (.refl hp) (.refl hp)

lemma label_cover (hp : Support i p) (sub : ∀ x ∈ p.val, Plus i (single x) q) :
    Plus i p q := by
  obtain ⟨x,hx⟩ := card_pos.mp p.property.1
  by_cases h : p.val.card = 2
  · obtain ⟨a,b,_,he⟩ := card_eq_two.mp h
    have ha : a ∈ p.val := by rw [he];simp
    have hb : b ∈ p.val := by rw [he];simp
    exact .cross hp (by simp [single,he]) (sub _ ha) (sub _ hb)
  have one : p.val = {x} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
    rw [card_singleton]
    have := p.property.2
    omega
  have hp' : p = single x := Subtype.ext one
  exact hp'.symm ▸ sub x hx

lemma closed_leaf (hx : ∀ p x, Raw i p (single x) → p = single x)
    (k : Plus i p q) : ∀ x, q = single x → p = single x := by
  induction k with
  | seed r =>
    rintro x rfl
    exact hx _ _ r
  | refl _ => exact fun _ h => h
  | trans _ _ ih jh => exact fun _ h => ih _ (jh _ h)
  | cross _ hv _ _ ih jh =>
    intro x e
    rw [ih x e,jh x e,union_self] at hv
    exact only_single hv

lemma plus_backwards (r : Raw i p q) (k : Returning i p q) : Plus i q p := by
  have hq := (plus_supported (.seed r)).2
  clear r
  unfold Returning at k
  induction k with
  | refl => exact .refl hq
  | tail _ e ih => exact .trans ih (.seed e)

variable [Fintype X]

lemma seed_mem {x : X} : x ∈ seedProfile i p ↔ Plus i (single x) p := by
  classical
  simp [seedProfile]

lemma seed_cover (hp : Support i p) : p.val ⊆ seedProfile i p :=
  fun _ hx => seed_mem.mpr (single_below hp _ hx)

lemma seed_sub (h : Plus i p q) : seedProfile i p ⊆ seedProfile i q :=
  fun _ hx => seed_mem.mpr (.trans (seed_mem.mp hx) h)

lemma seed_iff (hp : Support i p) : seedProfile i p ⊆ seedProfile i q ↔ Plus i p q :=
  ⟨fun k => label_cover hp (fun _ hx => seed_mem.mp (k (seed_cover hp hx))),seed_sub⟩

/-- `lem:core` For source tuples the supported closure already supplies a profile. -/
theorem tuple_profile (i : Input X) (hc : i.comparable = ∅) (hr : Residual i) :
    Admissible i (seedProfile i) := by
  refine ⟨fun _ hp => seed_cover hp,?_,?_,?_,?_,?_⟩
  · intro x
    ext y
    rw [seed_mem,mem_singleton]
    constructor
    · intro k
      have e := congrArg Subtype.val (closed_leaf hr.1 k x rfl)
      simpa [single] using e
    rintro rfl
    exact .refl (supported_single _ _)
  · intro p _ q hq k
    exact seed_sub (label_cover hq (fun _ hx => seed_mem.mp (k hx)))
  · intro p q r
    refine ⟨seed_sub (.seed r),?_⟩
    dsimp only
    rw [seed_iff (plus_supported (.seed r)).2]
    exact ⟨fun k => by_contra fun hn => hr.2.1 _ _ r hn k,plus_backwards r⟩
  · intro p q s
    obtain ⟨hp,hq⟩ := supported_pair (i:=i) (p:=p) (q:=q) (.inr (.inl s))
    dsimp only
    rw [seed_iff hp,seed_iff hq]
    exact hr.2.2 _ _ s
  intro p q s
  simp [hc] at s

end TreeThresholdsDraft.Proof
