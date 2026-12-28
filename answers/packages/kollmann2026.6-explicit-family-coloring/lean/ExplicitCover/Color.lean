module

public import ExplicitCover.Profiles

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {α β : Type} {T : Tree} {F : Finset α} {k : ℕ}
    {req : α → List (Position × Bool)} {o : Orientation}

lemma Opposed.impossible {l r : List (Position × Bool)} (h : Opposed l r)
    (a : Extends o l) (b : Extends o r) : False := by
  obtain ⟨p,s,h1,h2⟩ := h
  have e : s = !s := (a _ h1).symm.trans (b _ h2)
  cases s <;> contradiction

lemma agree {l r : List (Position × Bool)} (h : Extends o l) (g : Extends o r) :
    ¬Opposed l r := fun f => f.impossible h g

lemma of_demand (req : α → List (Position × Bool)) (F : Finset α) (c : α → ℕ)
    (h : ∀ v ∈ F, ∀ w ∈ F, Opposed (req v) (req w) → c v ≠ c w) :
    ∃ o : ℕ → Orientation, ∀ v ∈ F, Extends (o (c v)) (req v) := by
  classical
  let o : ℕ → Orientation := fun i p => decide (∃ w ∈ F, c w = i ∧ (p,true) ∈ req w)
  refine ⟨o,?_⟩
  rintro v hv ⟨p,b⟩ hb
  cases b
  · apply decide_eq_false
    rintro ⟨w,hw,k,t⟩
    exact h v hv w hw ⟨p,false,hb,t⟩ k.symm
  exact decide_eq_true ⟨v,hv,rfl,hb⟩

lemma color_iff_orient :
    Coloring F (fun v w => Opposed (req v) (req w)) k ↔
    ∃ rows : ℕ → Orientation, ∀ a ∈ F, ∃ i < k, Extends (rows i) (req a) := by
  constructor
  · rintro ⟨c,h,g⟩
    obtain ⟨o,w⟩ := of_demand req F c g
    exact ⟨o,fun a ha => ⟨_,h a ha,w a ha⟩⟩
  rintro ⟨rows,h⟩
  choose! c b g using h
  refine ⟨c,b,fun a ha v hv e q => ?_⟩
  have w := g a ha
  rw [q] at w
  exact e.impossible w (g v hv)

lemma requests_iff (T : Tree) (F : Finset α)
    (sets : α → Finset ℕ) (mode : α → Bool) (hf : ∀ a ∈ F, Target T (sets a)) (k : ℕ)
    (can : ∀ o, Minimal T (T.canonical o) ∧
      ∀ A, Target T A → ∀ s, Covers T (T.canonical o) A s ↔ Extends o (T.profile A s))
    (dec : ∀ S, Minimal T S → ∃ o, ∀ A, Target T A → ∀ s,
      Covers T S A s ↔ Extends o (T.profile A s)) :
    Requests T F sets mode k ↔ Coloring F
      (fun a b => Opposed (T.profile (sets a) (mode a)) (T.profile (sets b) (mode b))) k := by
  let r := fun a => T.profile (sets a) (mode a)
  rw [color_iff_orient (req := r)]
  constructor
  · rintro ⟨C,h,n,t⟩
    have choose_row : ∀ i : ℕ, i < C.length → ∃ o, ∀ a ∈ F,
        Covers T (C[i]?.getD []) (sets a) (mode a) → Extends o (r a) := by
      intro i hi
      obtain ⟨o,g⟩ := dec _ (n C[i] (List.getElem_mem _))
      refine ⟨o,fun a ha e => (g _ (hf a ha) _).mp ?_⟩
      simpa [List.getElem?_eq_getElem hi] using e
    choose! rows good using choose_row
    refine ⟨rows,fun a ha => ?_⟩
    obtain ⟨s,m,z⟩ := t a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨i.val,lt_of_lt_of_le i.isLt h,good _ i.isLt a ha
      (by simpa [List.getElem?_eq_getElem i.isLt] using z)⟩
  rintro ⟨rows,h⟩
  refine ⟨(List.range k).map (T.canonical ∘ rows),by simp,?_,?_⟩
  · intro S hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact (can _).1
  intro a ha
  obtain ⟨i,hi,m⟩ := h a ha
  exact ⟨T.canonical (rows i),List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,
    ((can _).2 _ (hf a ha) _).mpr m⟩

/-- `thm:mixed` The coloring equivalence for ordinary and survivor requests together. -/
theorem Proof.mixed_requests {α : Type} (T : Tree) (ht : T.labels.Nodup) (F : Finset α)
    (sets : α → Finset ℕ) (mode : α → Bool) (hf : ∀ a ∈ F, Target T (sets a)) (k : ℕ) :
    Requests T F sets mode k ↔ Coloring F
      (fun a b => Opposed (T.profile (sets a) (mode a)) (T.profile (sets b) (mode b))) k := by
  exact requests_iff T F sets mode hf k (Proof.canonical_profile T ht) (Proof.minimal_profile T ht)

/-- `thm:color` Ordinary covering of a listed family is equivalent to graph coloring. -/
theorem Proof.coverable_iff_colorable (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (k : ℕ) :
    Coverable T F k ↔ Coloring F (Conflict T) k := by
  exact Proof.mixed_requests T ht F id (fun _ => false) hf k

lemma coloring_map [DecidableEq β] (V : Finset α) (f : α → β) (g : β → β → Prop)
    (r : α → α → Prop) (eq : ∀ a ∈ V, ∀ b ∈ V, g (f a) (f b) ↔ r a b) :
    Coloring (V.image f) g k ↔ Coloring V r k := by
  constructor
  · rintro ⟨c,valid,good⟩
    exact ⟨c ∘ f,fun a ha => valid _ (mem_image_of_mem f ha),
      fun a ha b hb h => good _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb)
        ((eq _ ha _ hb).mpr h)⟩
  rintro ⟨c,valid,good⟩
  have back : ∀ y ∈ V.image f, ∃ i : ℕ, ∃ x ∈ V, f x = y ∧ c x = i := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨_,x,hx,rfl,rfl⟩
  choose! d hd using back
  refine ⟨d,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl,e⟩ := hd y hy
    rw [← e]
    exact valid _ hx
  intro y hy z hz h
  obtain ⟨a,ha,rfl,s⟩ := hd y hy
  obtain ⟨b,hb,rfl,t⟩ := hd z hz
  rw [← s,← t]
  exact good _ ha _ hb ((eq _ ha _ hb).mp h)

end ExplicitCover
