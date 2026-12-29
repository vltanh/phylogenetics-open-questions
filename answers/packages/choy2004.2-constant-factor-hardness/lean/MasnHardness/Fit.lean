module

public import MasnHardness.Comb

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

inductive Fits : Form α → Form α → Prop
  | tip (a : α) : Fits (.leaf a) (.leaf a)
  | left {t l r : Form α} : Fits t l → Fits t (.fork l r)
  | right {t l r : Form α} : Fits t r → Fits t (.fork l r)
  | same {t u l r : Form α} : Fits t l → Fits u r → Fits (.fork t u) (.fork l r)
  | flip {t u l r : Form α} : Fits t r → Fits u l → Fits (.fork t u) (.fork l r)

lemma Fits.self (t : Form α) : Fits t t := by
  induction t with
  | leaf a => exact .tip a
  | fork _ _ ih it => exact .same ih it

lemma Fits.pick {L R : List (Form α)} (h : L.Sublist R) (t : Form α) :
    Fits (comb L t) (comb R t) := by
  induction h with
  | slnil => exact Fits.self t
  | cons _ _ ih => exact .right ih
  | cons_cons x _ ih => exact .same (Fits.self x) ih

variable [DecidableEq α]

lemma Fits.tags (h : Fits t l) : t.tags ⊆ l.tags := by
  induction h with
  | tip => exact Subset.rfl
  | left _ ih => exact ih.trans subset_union_left
  | right _ ih => exact ih.trans subset_union_right
  | same _ _ ih it => exact union_subset_union ih it
  | flip _ _ ih it => exact union_subset (ih.trans subset_union_right) (it.trans subset_union_left)

lemma Fits.span {s : Form α} (hs : s.sound) (g : Fits t l) (m : l ∈ s.nodes) :
    Span (canonical s hs) (l.nodes : Set (Form α)) l t := by
  have e : ∀ {x y}, x ∈ s.nodes → Child x y → Edge (canonical s hs) x y :=
    fun h c => arc_iff.mpr ⟨h,c⟩
  induction g with
  | tip a => exact .tip (Form.contains_self _) ((canonical_tag hs).mpr ⟨rfl,leaf_node.mp m⟩)
  | @left t l r _ ih =>
    have c := (Child.left l r).isNode
    exact .pass (Form.contains_self _) (e m (.left _ _))
      ((ih (Form.nodes_sub m c)).mono (Form.nodes_sub c))
  | @right t l r _ ih =>
    have c := (Child.right l r).isNode
    exact .pass (Form.contains_self _) (e m (.right _ _))
      ((ih (Form.nodes_sub m c)).mono (Form.nodes_sub c))
  | @same t u l r _ _ ih it =>
    have c := (Child.left l r).isNode
    have d := (Child.right l r).isNode
    have k := Form.parts (Form.sound_of_mem hs m).2.2
    exact .fork (Form.contains_self _) (e m (.left _ _)) (e m (.right _ _))
      (Form.nodes_sub c) (Form.nodes_sub d) (Finset.disjoint_coe.mpr k)
      (ih (Form.nodes_sub m c)) (it (Form.nodes_sub m d))
  | @flip t u l r _ _ ih it =>
    have c := (Child.left l r).isNode
    have d := (Child.right l r).isNode
    have k := Form.parts (Form.sound_of_mem hs m).2.2
    exact .fork (Form.contains_self _) (e m (.right _ _)) (e m (.left _ _))
      (Form.nodes_sub d) (Form.nodes_sub c) (Finset.disjoint_coe.mpr k.symm)
      (ih (Form.nodes_sub m d)) (it (Form.nodes_sub m c))

lemma fits_of_span {s : Form α} {hs : s.sound} {D : Set (Form α)}
    (h : Span (canonical s hs) D l t) : Fits t l := by
  induction h with
  | tip _ g =>
    obtain ⟨rfl,_⟩ := (canonical_tag hs).mp g
    exact .tip _
  | pass _ g _ ih =>
    cases (arc_iff.mp g).2
    · exact .left ih
    · exact .right ih
  | fork _ e f _ _ d x y ih it =>
    cases (arc_iff.mp e).2 <;> cases (arc_iff.mp f).2
    · exact (Set.disjoint_left.mp d x.mem y.mem).elim
    · exact .same ih it
    · exact .flip ih it
    · exact (Set.disjoint_left.mp d x.mem y.mem).elim

def separated (G : Finset α) (L : List (Form α)) (t : Form α) :=
  ∀ x ∈ t.nodes, Disjoint x.tags G → ∃ y ∈ L, x.tags ⊆ y.tags

lemma separated.sub {G : Finset α} {L : List (Form α)} (h : separated G L t)
    (m : l ∈ t.nodes) : separated G L l :=
  fun x hx => h x (Form.nodes_sub m hx)

variable {G : Finset α} {L : List (Form α)} {s : Form α}

lemma separated.fork (x : separated G L l) (y : separated G L r)
    (h : ¬Disjoint (Form.fork l r).tags G) : separated G L (.fork l r) := by
  intro t ht d
  rw [Form.nodes,mem_insert,mem_union] at ht
  rcases ht with rfl|m|m
  · contradiction
  · exact x _ m d
  · exact y _ m d

lemma separated.one (L : List (Form α)) (g : Fits t s) : separated G (s::L) t :=
  fun _ m _ => ⟨s,List.mem_cons_self,(Form.desc m).1.trans g.tags⟩

lemma separated.more (s : Form α) (x : separated G L t) : separated G (s::L) t := by
  intro i h k
  obtain ⟨j,p,q⟩ := x i h k
  exact ⟨j,List.mem_cons_of_mem _ p,q⟩

lemma Fits.separate (h : Fits t (comb L s)) (d : Disjoint (collected L) s.tags)
    (p : ¬Disjoint t.tags s.tags) : separated s.tags L t := by
  induction L generalizing t with
  | nil =>
    intro x m g
    obtain ⟨a,ha⟩ := x.has_tag
    exact (disjoint_left.mp g ha (h.tags ((Form.desc m).1 ha))).elim
  | cons y ys ih =>
    rw [collected,disjoint_union_left] at d
    rw [comb] at h
    cases h with
    | left x => exact (p (d.1.mono_left x.tags)).elim
    | right x => exact (ih x d.2 p).more _
    | same x z =>
      have r := p
      rw [Form.tags,disjoint_union_left] at r
      exact separated.fork (separated.one _ x)
        ((ih z d.2 (fun e => r ⟨d.1.mono_left x.tags,e⟩)).more _) p
    | flip x z =>
      have r := p
      rw [Form.tags,disjoint_union_left] at r
      exact separated.fork ((ih x d.2 (fun e => r ⟨e,d.1.mono_left z.tags⟩)).more _)
        (separated.one _ z) p

end
end MasnHardnessChallenge
