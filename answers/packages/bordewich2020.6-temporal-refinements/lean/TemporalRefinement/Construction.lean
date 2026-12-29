module

public import TemporalRefinement.Attach
public import TemporalRefinement.Fresh
public import TemporalRefinement.Necessity
public import TemporalRefinement.Projection

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


theorem point_fit (hq : Set.InjOn q ({i} : Finset ℕ)) :
    Fits m (pointGraph (q i)) {i} q := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,hq,?_,?_,?_⟩
  all_goals simp [pointGraph,pre,post,temporal,treeChild]
  rfl

theorem point_has (ht : RowOk {i} t) : HasRow (pointGraph (q i)) {i} q t := by
  refine ⟨∅,by simp [pointGraph,switching],?_⟩
  intro C hC
  obtain ⟨hc,hs,_⟩ := ht.1 _ hC
  have := card_le_card hc
  rw [card_singleton] at this
  omega


variable {plan : Plan}

theorem Plays.execute (hs : Plays m P k) : ∃ s, Executes m P k s := by
  induction hs with
  | done h => exact ⟨_,.done h⟩
  | pick hm _ hb ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨_,.pick hm hs hb⟩

theorem Executes.realize (hs : Executes m P k plan) (hq : Set.InjOn q P.taxa)
    (hf : Disjoint (P.taxa.image q) F) :
    ∃ G, Assembly m P.taxa q plan G ∧ Fits m G P.taxa q ∧
      Disjoint G.vertices F ∧ (∀ i, Sum.inl i ∈ G.vertices → Sum.inl i ∈ P.taxa.image q) := by
  induction hs generalizing q F with
  | @done P k h =>
    obtain ⟨a,ha⟩ := card_eq_one.mp h
    rw [ha] at hq hf ⊢
    simp only [image_singleton] at hf ⊢
    exact ⟨pointGraph (q a),.single _ _,point_fit hq,hf,fun _ hi => hi⟩
  | @pick P x j k D s hm tail budget ih =>
    obtain ⟨p,r,hp',hr,he,hrest,hclear,haway,hlabels⟩ := prepare hm hq hf
    obtain ⟨H,has,hh,hfresh,hleft⟩ := ih hp' hclear
    obtain ⟨hf',hf''⟩ := disjoint_union_right.mp hfresh
    obtain ⟨G,h⟩ := fresh_fringe hm hh hq hr he hf'' hrest
    refine ⟨G,.extend h has,h.grow hh,?_,?_⟩
    · rw [h.cut]
      exact disjoint_union_left.mpr ⟨hf',haway⟩
    intro i hi
    rw [h.cut] at hi
    apply hlabels
    exact mem_union.mpr ((mem_union.mp hi).imp_left (hleft i))

theorem Executes.output (hs : Executes m P k plan) :
    ∃ G, Written m P.taxa plan G := by
  obtain ⟨G,has,_,_,ht⟩ := hs.realize (q := Sum.inl) Sum.inl_injective.injOn (F := ∅) (by simp)
  refine ⟨G,has,?_⟩
  intro i hi
  obtain ⟨j,hj,he⟩ := mem_image.mp (ht _ hi)
  exact Sum.inl.inj he ▸ hj

theorem Assembly.sound (hp : good P) (hs : Executes m P k plan) (has : Assembly m X q plan G)
    (eq : P.taxa = X) :
    Fits m G P.taxa q ∧ rank G ≤ k ∧ (∀ t ∈ P.rows, HasRow G P.taxa q t) ∧
    (P.taxa.card = 1 → ∀ v ∈ G.vertices, v = G.root) := by
  induction has generalizing P k with
  | single i q =>
    rw [eq]
    have ht (t : Row) (hi : t ∈ P.rows) : RowOk {i} t := eq ▸ hp.2.2 t hi
    have hi : Set.InjOn q ({i} : Finset ℕ) := by
      intro a ha b hb _
      exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
    exact ⟨point_fit hi,by simp [pointGraph,rank],fun t hu => point_has (ht t hu),
      fun _ _ hv => mem_singleton.mp hv⟩
  | @extend G H X q p x D r s h _ ih =>
    subst X
    cases hs with
    | pick hm tail budget =>
      obtain ⟨hh,hk,ht,_⟩ := ih (hm.good hp) tail rfl
      refine ⟨h.grow hh,?_,?_,?_⟩
      · rw [h.charge]
        exact (Nat.add_le_add_right hk _).trans budget
      · intro t hu
        exact (h.has_iff (hp.2.2 t hu)).mpr ⟨hm.cover _ hu,ht _ (restrict_mem.mpr ⟨_,hu,rfl⟩)⟩
      intro hn
      have := hm.many
      omega

theorem written_witness (hp : good P) (hs : Executes m P k plan) (hw : Written m P.taxa plan G) :
    valid m G P.taxa ∧ rank G ≤ k ∧ ∀ t ∈ P.rows, Displays G P.taxa t := by
  obtain ⟨hg,hk,hrows,hr⟩ := Assembly.sound hp hs hw.1 rfl
  exact ⟨as_valid hg hw.2 hr,hk,hrows⟩

theorem picks_to_network (hp : good P) (hs : Plays m P k) : Feasible m P k := by
  obtain ⟨_,h⟩ := hs.execute
  obtain ⟨G,hg⟩ := h.output
  exact ⟨G,written_witness hp h hg⟩

theorem temporal_iff (hp : good P) : Feasible m P k ↔ Plays m P k :=
  ⟨network_to_picks hp,picks_to_network hp⟩

theorem shared_safe {m : Bool} {P : Profile} {x y k : ℕ} (hp : good P) (h : Shared P x y) :
    Feasible m P k ↔ Feasible m (restrict P x) k := by
  rw [temporal_iff hp,temporal_iff ((h.move m).good hp),shared_play hp h]

end TemporalRefinement
