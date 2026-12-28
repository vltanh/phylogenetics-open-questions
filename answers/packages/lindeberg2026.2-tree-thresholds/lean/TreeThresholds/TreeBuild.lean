module

public import TreeThresholds.TreeDescend

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

namespace Hierarchy

variable {X : Type*} [Fintype X] [DecidableEq X] {T : RankedTree X}

abbrev Node (T : RankedTree X) := ↥T.clusters

def arc (u v : Node T) : Prop :=
  v.val ⊂ u.val ∧ ∀ w : Node T, v.val ⊂ w.val → u.val ⊆ w.val

def leaf (T : RankedTree X) (x : X) : Node T := ⟨{x},(T.singletonLeaf x).1⟩

variable {u v w : Node T}

lemma up (k : v.val ⊂ u.val) : ∃ w : Node T, arc w v := by
  classical
  let B := T.clusters.filter fun b => v.val ⊂ b
  have ne : B.Nonempty := ⟨u.val,mem_filter.mpr ⟨u.property,k⟩⟩
  obtain ⟨b,hb,minb⟩ := exists_min_image B T.rank ne
  obtain ⟨hm,hs⟩ := mem_filter.mp hb
  refine ⟨⟨b,hm⟩,hs,?_⟩
  intro a ha
  obtain ⟨x,hx⟩ := T.nonempty _ v.property
  exact nest hm a.property (hs.1 hx) (ha.1 hx) (minb _ (mem_filter.mpr ⟨a.property,ha⟩))

lemma path : ReflTransGen arc u v ↔ v.val ⊆ u.val := by
  constructor
  · intro e
    induction e with
    | refl => exact Subset.rfl
    | tail _ e ih => exact e.1.1.trans ih
  intro k
  generalize eq : u.val.card - v.val.card = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases e : u.val ⊆ v.val
    · obtain rfl : u = v := Subtype.ext (Subset.antisymm e k)
      exact .refl
    have h : v.val ⊂ u.val := ⟨k,e⟩
    obtain ⟨w,g⟩ := up h
    have : u.val.card - w.val.card < n := by
      have := card_lt_card g.1
      have := card_lt_card h
      omega
    exact (ih _ this (g.2 u h) rfl).tail g

def graph (T : RankedTree X) : Diagram X (Node T) where
  edge := arc
  rank v := v.val.card
  lower h := card_lt_card h.1
  leaf := leaf T
  labels := fun _ _ h => singleton_injective (congrArg Subtype.val h)
  sinks v := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := T.nonempty _ v.property
      have k := path.mpr (show (leaf T x).val ⊆ v.val from singleton_subset_iff.mpr hx)
      exact ⟨x,(k.cases_head.resolve_right (by rintro ⟨w,e,_⟩; exact h ⟨w,e⟩)).symm⟩
    rintro ⟨x,rfl⟩ ⟨w,e⟩
    have small : w.val.card < 1 := by simpa only [leaf,card_singleton] using card_lt_card e.1
    exact small.not_ge (card_pos.mpr (T.nonempty _ w.property))

lemma tree (T : RankedTree X) : (graph T).IsTree := by
  refine ⟨⟨⟨univ,T.hasRoot⟩,fun _ => path.mpr (subset_univ _)⟩,?_⟩
  intro a b _ e f
  exact Subtype.ext (Subset.antisymm (e.2 b f.1) (f.2 a e.1))

lemma full (T : RankedTree X) : (graph T).NoUnary := by
  intro a b e
  obtain ⟨x,hx,hx'⟩ := not_subset.mp e.1.2
  have k := path.mpr (show (leaf T x).val ⊆ a.val from singleton_subset_iff.mpr hx)
  rcases k.cases_head with he | ⟨w,f,h⟩
  · subst a
    have small : b.val.card < 1 := by simpa only [leaf,card_singleton] using card_lt_card e.1
    exact (small.not_ge (card_pos.mpr (T.nonempty _ b.property))).elim
  exact ⟨w,f,by rintro rfl;exact hx' (path.mp h (mem_singleton_self _))⟩

lemma least {p : Label X} (h : LeastCluster T p u.val) : (graph T).Least p u := by
  refine ⟨fun x hx => path.mpr (singleton_subset_iff.mpr (h.2.1 hx)),?_⟩
  intro a ha
  exact path.mpr (h.2.2 _ a.property (fun x hx => path.mp (ha x hx) (mem_singleton_self _)))

lemma realizes {i : Input X} (h : SatisfiesTree i T) : (graph T).Realizes i := by
  obtain ⟨d,k⟩ := from_tree T
  choose b hb using k.lca
  let l (p : Label X) : Node T := ⟨b p,(hb p).1.1⟩
  refine ⟨l,fun p _ => least (hb p).1,tests_transfer (r:=WeakTree T) ?_ h⟩
  intro p q _ _
  exact (weak_eq (hb p).1 (hb q).1).trans (path (u:=l q) (v:=l p)).symm

end Hierarchy

end TreeThresholdsDraft.Proof
