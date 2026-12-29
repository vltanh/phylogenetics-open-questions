module

public import NearStack.RestoreIso
public import NearStack.Fork

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Restore

variable {N M D E : Network} {f F : ℤ → ℤ} {a b c p q r g u v : ℤ}

variable {S : Finset ℤ} {x y z : ℤ}

lemma avoid_trim (hk : Trim N D S b) (cut : Cut N S b)
    (hn : x ∉ S) (ha : Avoid N c x) : Avoid D c x := by
  have aux (u : ℤ) (p : ReflTransGen (rel (N.arcs.filter fun e => e.1 ≠ c ∧ e.2 ≠ c)) N.root u) :
      (u ∉ S → Avoid D c u) ∧
      (u ∈ S → ∀ v, v ∉ S → rel N.arcs u v → v ≠ c → Avoid D c v) := by
    induction p with
    | refl =>
      have h : D.root ≠ c := hk.root.symm ▸ ha.1
      exact ⟨fun _ => ⟨h,ha.1,hk.root ▸ .refl⟩,fun hu => (cut.keep hu).elim⟩
    | @tail u v _ e ih =>
      obtain ⟨ev,_,hnv⟩ := mem_filter.mp e
      constructor
      · intro hv
        by_cases hu : u ∈ S
        · exact ih.2 hu v hv ev hnv
        exact avoid_next (ih.1 hu) ((hk.edges u v).mpr ⟨hu,hv,.inl ev⟩) hnv
      intro hv z hz ez ne
      have hu := (cut.front hv hz ez).2.2.1 _ ev
      exact avoid_next (ih.1 hu) ((hk.edges u z).mpr ⟨hu,hz,.inr ⟨v,hv,ev,ez⟩⟩) ne
  exact (aux x ha.2.2).1 hn

lemma avoid_expand (hk : Trim N D S b) (hc : c ∉ S) (ha : Avoid D c x) :
    Avoid N c x := by
  have aux (u : ℤ) (p : ReflTransGen (rel (D.arcs.filter fun e => e.1 ≠ c ∧ e.2 ≠ c)) D.root u) :
      Avoid N c u := by
    induction p with
    | refl =>
      have h : N.root ≠ c := hk.root ▸ ha.1
      rw [hk.root]
      exact ⟨h,h,.refl⟩
    | @tail u v _ e ih =>
      obtain ⟨ev,_,hnv⟩ := mem_filter.mp e
      rcases ((hk.edges u v).mp ev).2.2 with h|⟨w,hw,huw,hwv⟩
      · exact avoid_next ih h hnv
      exact avoid_next (avoid_next ih huw (fun he => hc (he ▸ hw))) hwv hnv
  exact aux x ha.2.2

lemma trim_visible (hN : N.Normal) (hk : Trim N D S b) (cut : Cut N S b)
    (hc : c ∈ N.nodes) (hs : c ∉ S) (nb : b ∉ N.visible c) :
    D.visible c = N.visible c := by
  have hD : c ∈ D.nodes := hk.nodes.symm ▸ mem_sdiff.mpr ⟨hc,hs⟩
  ext x
  rw [mem_visible hk.normal,mem_visible hN,hk.leaves,mem_erase]
  constructor
  · rintro ⟨⟨hne,hx⟩,_,hn⟩
    exact ⟨hx,hc,fun h => hn (avoid_trim hk cut (fun hm => hne ((cut.labels x hx).mp hm)) h)⟩
  rintro ⟨hx,_,hn⟩
  exact ⟨⟨fun h => nb (h ▸ (mem_visible hN).mpr ⟨hx,hc,hn⟩),hx⟩,hD,
    fun h => hn (avoid_expand hk hs h)⟩

lemma as_fork (h : CutFork N a b p g r c) : Fork N a b p r g := by
  have ne := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
  exact ⟨by grind,h.la,h.lb,mem_filter.mpr ⟨head_node h.pr,h.ir⟩,
    h.pa,h.rb,h.pr,h.gr,by grind⟩

lemma other_visible (hN : N.Normal) (h : CutFork N a b p g r c) :
    N.visible c = N.visible g := by
  refine Subset.antisymm (child_visible hN h.gc h.ic) ?_
  intro x hx
  have hl := vis_leaf hN hx
  refine (visible_iff hN hl (head_node h.gc)).mpr ?_
  intro A ha
  have hh := visible_switch hN ha hx
  have hn : g ≠ x := fun e => no_leaf_edge (e.symm ▸ hl) h.gc
  obtain ⟨u,e,p'⟩ := hh.cases_head.resolve_left hn
  have ne := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
  rcases binary_children h.og h.gc h.gr (by grind) (ha.1 e) with e'|e'
  · exact e' ▸ p'
  have hr := as_fork h
  have ex := hr.only_b hN (e' ▸ reach_lift ha.1 p') (retic_not_leaf hN hr.ret hl)
  exact False.elim (hr.b_out hN (ex ▸ hx))

lemma trimmed_fork (hN : N.Normal) (h : CutFork N a b p g r c)
    (hk : Trim N D {p,g,r,b} b) (cut : Cut N {p,g,r,b} b) :
    D.visible c = N.visible g ∧ D.inDegree c = 1 ∧ ¬ D.ReticChild c := by
  have hc : c ∉ ({p,g,r,b} : Finset ℤ) := by
    have ne := h.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
    simp only [mem_insert,mem_singleton]
    grind
  have nb : b ∉ N.visible c := by
    rw [other_visible hN h]
    exact (as_fork h).b_out hN
  exact ⟨(trim_visible hN hk cut (head_node h.gc) hc nb).trans (other_visible hN h),
    (hk.degree c hc).trans h.ic,
    fun e => (cut.front (by simp) hc h.gc).2.2.2.2 ((hk.child c hc).mp e)⟩

end Restore
end NearStackProof
