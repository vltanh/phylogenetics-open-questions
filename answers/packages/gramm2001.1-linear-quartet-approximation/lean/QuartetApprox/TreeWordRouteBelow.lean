module
public import QuartetApprox.TreeWordRouteScope
@[expose] public section
namespace QuartetApprox.TreeWordRouteStream

/-- Backbone edges strictly below an edge. Unlike the installed reference,
this is a fixed finite table once a backbone template has been chosen. -/
def lowerEdges : Tree Nat → Finset Nat → List (Finset Nat)
  | .tip _, _ => []
  | .fork l r, e => if e=clade (.fork l r) then edgeNames l++edgeNames r
      else if e∈edgeNames l then lowerEdges l e else lowerEdges r e

theorem below_clade (B : Tree Nat) (G : Finset Nat → Finset Nat)
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B,(labels (U e)).Perm (none::(G e).toList.map some))
    (e : Finset Nat) (he : e∈edgeNames B) :
    clade (edgeBelow U B e)=e∪(lowerEdges B e).toFinset.biUnion G := by
  induction B with
  | tip x =>
    have heq : e={x} := by simpa only [edgeNames,List.mem_singleton] using he
    subst e
    simp [edgeBelow,lowerEdges,clade,labels]
  | fork l r hl hr =>
    have hUl : ∀ e∈edgeNames l,(labels (U e)).Perm (none::(G e).toList.map some) :=
      fun q hq => hU q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
    have hUr : ∀ e∈edgeNames r,(labels (U e)).Perm (none::(G e).toList.map some) :=
      fun q hq => hU q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
    by_cases root : e=clade (.fork l r)
    · subst e
      simp only [edgeBelow,lowerEdges,ite_true,clade_fork]
      rw [clade_install l G U hUl,clade_install r G U hUr]
      simp only [List.toFinset_append,Finset.union_biUnion]
      ext x
      simp only [Finset.mem_union]
      tauto
    · by_cases left : e∈edgeNames l
      · simpa only [edgeBelow,lowerEdges,ite_eq_right root,ite_eq_left left] using hl hUl left
      · have right : e∈edgeNames r := by
          have hc : e∈edgeNames l++edgeNames r := (List.mem_cons.mp he).resolve_left root
          exact (List.mem_append.mp hc).resolve_left left
        simpa only [edgeBelow,lowerEdges,ite_eq_right root,ite_eq_right left] using hr hUr right

/-- Exact lower-marker membership uses only the leaf's backbone membership
and its placement edge's fixed strict-descendant table. -/
theorem below_membership (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (e : Finset Nat) (he : e∈edgeNames B) (x : Nat) :
    x∈labels (edgeBelow (sortedReference (placementGroup extra loc)) B e) ↔
      x∈e ∨ (x∈extra ∧ loc x∈lowerEdges B e) := by
  rw [← mem_clade,below_clade B (placementGroup extra loc)
    (sortedReference (placementGroup extra loc)) (fun q _ => sortedReference_labels _ q) e he]
  simp only [Finset.mem_union,Finset.mem_biUnion,List.mem_toFinset,placementGroup,Finset.mem_filter]
  constructor
  · rintro (h | ⟨q,hq,hx,heq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx,heq ▸ hq⟩
  · rintro (h | ⟨hx,hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨loc x,hq,hx,rfl⟩

end QuartetApprox.TreeWordRouteStream
