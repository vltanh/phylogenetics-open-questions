module

public import NearStack.Restore
public import NearStack.MakeCutCherry

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N M : Network} {a b p q r g c u v x y : ℤ}

namespace Fork

lemma ordinary_parent (hN : N.Normal) (ep : rel N.arcs p r) (eg : rel N.arcs g r)
    (sep : p ≠ g) (hr : r ∈ N.retics) :
    N.inDegree p = 1 ∧ N.outDegree p = 2 := by
  have hn : p ≠ N.root := by
    intro he
    exact incomparable_parents hN eg ep sep.symm (he.symm ▸ root_reachable hN (tail_node eg))
  have h := retic_parent_tree hN ep hr
  exact ⟨((hN.2.2.2.1 _ (tail_node ep) hn).resolve_right
    (fun k => h (mem_filter.mpr ⟨tail_node ep,k.1⟩))).1,tree_out hN ep h⟩

lemma with_child (hN : N.Normal) (k : Fork N a b p r g) : ∃ c, CutFork N a b p g r c := by
  obtain ⟨c,gc,ic,cr⟩ := retic_side hN k.gr k.ret
  obtain ⟨ip,op⟩ := ordinary_parent hN k.pr k.gr k.sep k.ret
  obtain ⟨ig,og⟩ := ordinary_parent hN k.gr k.pr k.sep.symm k.ret
  have ir := (mem_filter.mp k.ret).2
  have ar := retic_not_leaf hN k.ret k.left
  have br := retic_not_leaf hN k.ret k.right
  have pg := k.sep
  have ab := k.ne
  have ap : a ≠ p := by rintro rfl; exact no_leaf_edge k.left k.pa
  have ag : a ≠ g := by rintro rfl; exact no_leaf_edge k.left k.gr
  have bp : b ≠ p := by rintro rfl; exact no_leaf_edge k.right k.pa
  have bg : b ≠ g := by rintro rfl; exact no_leaf_edge k.right k.gr
  have ac : a ≠ c := by rintro rfl; exact pg (parent_eq ic k.pa gc)
  have bc : b ≠ c := by
    rintro rfl
    have rg := parent_eq ic k.rb gc
    rw [rg] at ir
    omega
  have pc : p ≠ c := by
    rintro rfl
    exact incomparable_parents hN k.pr k.gr pg (.single gc)
  have gc' : g ≠ c := by rintro rfl; exact no_cycle hN gc .refl
  refine ⟨c,?_,k.left,k.right,k.pa,k.pr,gc,k.gr,k.rb,ip,ig,ir,ic,op,og,retic_out hN k.ret⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil]
  grind

end Fork

namespace CutFork

lemma clear_head (hN : N.Normal) (hs : N.NoNearSiblings) (h : CutFork N a b p g r c) :
    ¬ N.ReticChild c := by
  have ne := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
  rintro ⟨v,hv,e⟩
  have hn : r ≠ v := by
    rintro rfl
    have := binary_parents h.ir h.pr h.gr (by grind) e
    grind
  have oc : N.outDegree c = 2 :=
    tree_out hN e (by
      intro ht
      have := (mem_filter.mp ht).2
      have := h.ic
      omega)
  exact hs g c r v hn h.ig h.og h.ic oc (mem_filter.mpr ⟨head_node h.gr,h.ir⟩)
    hv h.gr h.gc e

lemma cut (hN : N.Normal) (hs : N.NoNearSiblings) (h : CutFork N a b p g r c) :
    Cut N {p,g,r,b} b := by
  have ne := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
  have ha : a ∉ ({p,g,r,b} : Finset ℤ) := by simp only [mem_insert,mem_singleton]; grind
  have hc : c ∉ ({p,g,r,b} : Finset ℤ) := by simp only [mem_insert,mem_singleton]; grind
  have np (w : ℤ) (e : rel N.arcs p w) := binary_children h.op h.pa h.pr (by grind) e
  have ng (w : ℤ) (e : rel N.arcs g w) := binary_children h.og h.gc h.gr (by grind) e
  have nr (w : ℤ) (e : rel N.arcs r w) := child_eq h.or' e h.rb
  have nb (w : ℤ) (e : rel N.arcs b w) := no_leaf_edge h.lb e
  have src (x u : ℤ) (hu : u = p ∨ u = g) (e : rel N.arcs x u) :
      x ∉ ({p,g,r,b} : Finset ℤ) := by
    simp only [mem_insert,mem_singleton]
    grind
  have endp (z : ℤ) (hz : z ∉ ({p,g,r,b} : Finset ℤ)) (e : rel N.arcs p z) : z = a :=
    (np z e).resolve_right (fun he => hz (by simp [he]))
  have endg (z : ℤ) (hz : z ∉ ({p,g,r,b} : Finset ℤ)) (e : rel N.arcs g z) : z = c :=
    (ng z e).resolve_right (fun he => hz (by simp [he]))
  refine ⟨?_,?_,?_,?_⟩
  · have hp := h.ip
    have hg := h.ig
    have hr := h.ir
    have hb := head_nonroot hN h.rb
    have h0 := hN.1
    simp only [mem_insert,mem_singleton]
    grind
  · intro x hx
    have xp : x ≠ p := by rintro rfl; exact no_leaf_edge hx h.pa
    have xg : x ≠ g := by rintro rfl; exact no_leaf_edge hx h.gc
    have xr : x ≠ r := by rintro rfl; exact no_leaf_edge hx h.rb
    simp [xp,xg,xr]
  · intro x u hx e hu
    simp only [mem_insert,mem_singleton] at hu hx
    rcases hu with rfl|rfl|rfl|rfl
    · exact ⟨a,ha,h.pa⟩
    · exact ⟨c,hc,h.gc⟩
    · have := binary_parents h.ir h.pr h.gr (by grind) e
      grind
    have := Restore.leaf_parent hN h.lb h.rb e
    grind
  · intro u y hu hy e
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · cases endp y hy e
      refine ⟨h.ip,leaf_in hN h.la (head_nonroot hN h.pa),fun x => src x _ (.inl rfl),
        fun z hz ez => (endp z hz ez).symm,?_⟩
      rintro ⟨w,_,ew⟩
      exact no_leaf_edge h.la ew
    · cases endg y hy e
      exact ⟨h.ig,h.ic,fun x => src x _ (.inr rfl),
        fun z hz ez => (endg z hz ez).symm,h.clear_head hN hs⟩
    · exact (hy (by simp [nr y e])).elim
    exact (nb y e).elim

end CutFork

lemma cut_fork (hN : N.Normal) (hs : N.NoNearSiblings) (h : N.OtherParent a b g) :
    ∃ p r c, CutFork N a b p g r c ∧ Cut N {p,g,r,b} b := by
  obtain ⟨p,r,k⟩ := make_fork h
  obtain ⟨c,j⟩ := k.with_child hN
  exact ⟨p,r,c,j,j.cut hN hs⟩

end NearStackProof
