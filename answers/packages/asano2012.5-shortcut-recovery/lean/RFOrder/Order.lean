module
public import RFOrder.Rank
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

theorem transport {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (e : V ≃ W) (same : ∀ x, code H (e x) = code G x) :
    sameOrder G H e ∧ ∀ i, e (G.tip i) = H.tip i := by
  have sets : ∀ x, cl H (e x) = cl G x := fun x => (Prod.mk.inj (same x)).1
  have nums : ∀ x, rank H (e x) = rank G x := fun x => (Prod.mk.inj (same x)).2
  have rel : sameOrder G H e := by
    intro x y
    rw [readOrder G p, readOrder H q, sets, sets, nums, nums]
  refine ⟨rel, fun i => ?_⟩
  obtain ⟨x,hx⟩ := e.surjective (H.tip i)
  have m : i ∈ cl H (e x) := by rw [hx]; exact mem_filter.mpr ⟨mem_univ _, .refl⟩
  rw [sets] at m
  have path := (rel x (G.tip i)).mp (mem_filter.mp m).2
  rw [hx] at path
  exact (H.terminal i _ path).symm

theorem coverArc {V L : Type} (G : Net V L) (x y : V) (h : cover G x y) :
    G.arc x y := by
  obtain ⟨path,ne,imm⟩ := h
  cases path with
  | refl => exact False.elim (ne rfl)
  | @tail z _ p last =>
    rcases imm z p (.single last) with rfl|eq
    · exact last
    exact False.elim (G.proper _ _ last eq)

theorem transferCover {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x y : V) : cover G x y ↔ cover H (e x) (e y) := by
  unfold sameOrder at ord
  simp only [cover, ← ord, ne_eq, e.injective.eq_iff]
  refine and_congr_right (fun _ => and_congr_right fun _ => ?_)
  constructor
  · intro h z
    obtain ⟨u,rfl⟩ := e.surjective z
    simp only [← ord, e.injective.eq_iff]
    exact h u
  intro h u
  simpa only [← ord, e.injective.eq_iff] using h (e u)

theorem transferToken {V W L : Type} (G : Net V L) (H : Net W L) (e : V ≃ W)
    (ord : sameOrder G H e) (x : V) : token G x ↔ token H (e x) := by
  have same := transferCover G H e ord
  constructor
  · rintro ⟨⟨y,hy,uniq⟩,par⟩
    refine ⟨⟨e y,(same _ _).mp hy,?_⟩,?_⟩
    · intro z h
      obtain ⟨w,rfl⟩ := e.surjective z
      exact congrArg e (uniq w ((same _ _).mpr h))
    intro a b ha hb
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    exact congrArg e (par u v ((same _ _).mpr ha) ((same _ _).mpr hb))
  rintro ⟨⟨y,hy,uniq⟩,par⟩
  obtain ⟨z,rfl⟩ := e.surjective y
  refine ⟨⟨z,(same _ _).mpr hy,fun w hw => e.injective (uniq _ ((same _ _).mp hw))⟩,?_⟩
  exact fun a b ha hb => e.injective (par _ _ ((same _ _).mp ha) ((same _ _).mp hb))

theorem forced {V L : Type} (G : Net V L) (r : reduced G) :
    completeMarks G (token G) := by
  intro x h
  by_contra none
  obtain ⟨⟨y,hy,one⟩,par⟩ := h
  apply r x
  · refine ⟨y,coverArc G x y hy,fun z hz => one z ?_⟩
    by_contra miss
    exact none (.inl ⟨z,hz,miss⟩)
  intro u v hu hv
  have allp : ∀ z, G.arc z x → cover G z x := by
    intro z hzx
    by_contra miss
    exact none (.inr ⟨z,hzx,miss⟩)
  exact par u v (allp u hu) (allp v hv)

theorem smaller {V L : Type} [Fintype V] (G : Net V L) (x y : V)
    (xy : reach G x y) (ne : x ≠ y) : size G y < size G x := by
  apply card_lt_card
  constructor
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, xy.trans (mem_filter.mp hz).2⟩
  intro sub
  have h := sub (show x ∈ univ.filter (fun z => reach G x z) from
    mem_filter.mpr ⟨mem_univ _, .refl⟩)
  exact ne (G.anti x y xy (mem_filter.mp h).2)

end RFOrder
