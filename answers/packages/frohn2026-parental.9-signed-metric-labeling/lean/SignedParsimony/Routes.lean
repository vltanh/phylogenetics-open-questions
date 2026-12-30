module

public import SignedParsimony.Signs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {label : Character} {u v a b h k c w : ℕ} {p : Assignment}

lemma valid_free_prior (bin : N.Binary) (ha : a ∈ free N) (q : TreePath N w a) :
    w ∈ free N := by
  induction q with
  | refl => exact ha
  | tail _ e ih => exact ih (free_prev bin (mem_sdiff.mp ha).1 e.1)

lemma same_flips (bin : N.Binary) (ha : a ∈ free N) (q : TreePath N c a)
    (good : ∀ u ∈ free N, ∀ v ∈ free N, treeArc N u v →
      TransGen (arcRel N.arcs) c v → TreePath N v a → p u = p v) : p c = p a := by
  suffices ∀ w, TreePath N c w → TreePath N w a → p c = p w from this _ q .refl
  intro w r
  induction r with
  | refl => exact fun _ => rfl
  | @tail j l t e ih =>
    intro f
    exact (ih (.head e f)).trans (good j (valid_free_prior bin ha (.head e f)) l
      (valid_free_prior bin ha f) e (.tail' (path_lift t) e.1) f)

lemma common_fork (bin : N.Binary) (ha : a ∈ free N) (hb : b ∈ free N) :
    ∃ c, TreePath N c a ∧ TreePath N c b ∧
      ∀ v, TransGen (arcRel N.arcs) c v → TreePath N v a → ¬ TreePath N v b := by
  let R := fun x y : ↥N.nodes => TransGen (arcRel N.arcs) y.val x.val
  let : IsTrans _ R := ⟨fun _ _ _ h k => TransGen.trans k h⟩
  let : Std.Irrefl R := ⟨fun v => bin.2.2.1 _⟩
  let C : Set ↥N.nodes := {v | TreePath N v.val a ∧ TreePath N v.val b}
  have ne : C.Nonempty := ⟨⟨_,root_in _⟩,base_path (mem_sdiff.mp ha).1,base_path (mem_sdiff.mp hb).1⟩
  obtain ⟨u,hu,hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min C ne
  refine ⟨u.val,hu.1,hu.2,?_⟩
  intro v t l r
  have n := base_node (mem_sdiff.mp (valid_free_prior bin ha l)).1
  exact hmin ⟨v,n⟩ ⟨l,r⟩ t

lemma same_clean (s : SemiSimplex N) (g : disjointGalls N) (hp : flipRules N label p)
    (ph : parentPair N (a,b) h) (far : ¬ triangle N a b) (q : TreePath N c a)
    (lowest : ∀ v, TransGen (arcRel N.arcs) c v → TreePath N v a → ¬ TreePath N v b) :
    p c = p a := by
  refine same_flips s.1.1 (pair_free s ph).1 q ?_
  intro u hu v hv e t f
  apply hp.1 _ hu _ hv e.1
  rintro ⟨k,pk,_⟩
  have back : ¬ TreePath N v u := fun r =>
    s.1.1.2.2.1 u (.head' e.1 (path_lift r))
  have he : h = k := g _ ph.1 _ pk.1 _ _ e ⟨a,b,ph.2,f,lowest _ t f⟩
    ⟨v,u,(pair_flip pk).2,.refl,back⟩
  exact far ((near_iff s ph).mp (he.symm ▸ (near_iff s pk).mpr (.inl e.1)))

/-- `cor:classes` -/
theorem disjoint_balance (N : Network) (hs : SemiSimplex N) (hg : disjointGalls N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    Balanced (signedReduction N label) ↔ ∀ h ∈ N.reticulations, near N h := by
  rw [balance_rules N hs label valid]
  constructor
  · rintro ⟨p,hp⟩ h hh
    have pp : parentPair N (first N h,last N h) h := ⟨hh,(parent_pair hh).1⟩
    apply (near_iff hs pp).mpr
    by_contra far
    obtain ⟨ha,hb,_⟩ := parent_data hs hh
    obtain ⟨c,f,l,minimal⟩ := common_fork hs.1.1 ha hb
    have hl := same_clean hs hg hp pp far f minimal
    have hr := same_clean hs hg hp (pair_flip pp) (fun e => far (triangle_rev.mp e)) l
      (fun v t q r => minimal v t r q)
    exact hp.2 _ _ _ pp far (hl.symm.trans hr)
  intro all
  exact ⟨fun _ => false,fun _ _ _ _ _ _ => rfl,fun _ _ h ph far =>
    (far ((near_iff hs ph).mp (all h ph.1))).elim⟩

lemma normal_no_arc (hn : N.Normal) (ph : parentPair N (u,v) h) : (u,v) ∉ N.arcs := by
  intro e
  have a : (u,h) ∈ N.arcs := first_arc ph
  have b : (v,h) ∈ N.arcs := last_arc ph
  have x : (u,v) ≠ (u,h) := fun he => arc_ne hn.1.1 b (Prod.mk.inj he).2
  have y : (v,h) ≠ (u,h) := fun he => arc_ne hn.1.1 e (Prod.mk.inj he).1.symm
  exact hn.2 _ a (.tail (.single (mem_erase.mpr ⟨x,e⟩)) (mem_erase.mpr ⟨y,b⟩))

/-- `cor:classes` -/
theorem normal_unbalanced (N : Network) (hn : N.Normal) (hs : SemiSimplex N)
    (hr : N.reticulations.Nonempty) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    ¬ Balanced (signedReduction N label) := by
  rw [balance_rules N hs label valid]
  rintro ⟨p,hp⟩
  have eq (v) (hv : v ∈ free N) : p N.root = p v := by
    refine same_flips hn.1.1 hv (base_path (mem_sdiff.mp hv).1) ?_
    intro u hu w hw e _ _
    exact hp.1 _ hu _ hw e.1 (fun ⟨_,q,_⟩ => normal_no_arc hn q e.1)
  obtain ⟨h,hh⟩ := hr
  have ph : parentPair N (first N h,last N h) h := ⟨hh,(parent_pair hh).1⟩
  obtain ⟨ha,hb,_⟩ := parent_data hs hh
  exact hp.2 _ _ h ph (fun t => t.elim (normal_no_arc hn ph) (normal_no_arc hn (pair_flip ph)))
    ((eq _ ha).symm.trans (eq _ hb))

end SignedParsimony
