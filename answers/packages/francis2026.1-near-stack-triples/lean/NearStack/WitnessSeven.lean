module

public import NearStack.WitnessPaths

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Witness

set_option maxHeartbeats 1600000

variable {N : Network} {A : Finset Arc} {u v w x y z : ℤ}

lemma clusterSeven0346 :
    Cluster witnessSeven {0,3,4,6,-3,-4,-6,-7,-11,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-7,-9),(-10,-12)} (-3) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven1246 :
    Cluster witnessSeven {1,2,4,6,-2,-5,-6,-11,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-4,-6),(-8,-9),(-10,-12)} (-2) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven0356 :
    Cluster witnessSeven {0,3,5,6,-3,-4,-7,-9,-10,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-4,-6),(-8,-9),(-11,-12)} (-3) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven1256 :
    Cluster witnessSeven {1,2,5,6,-2,-5,-8,-9,-10,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-7,-9),(-11,-12)} (-8) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma no45 : ¬ witnessSeven.HasTriple 4 5 6 := by
  rintro ⟨_,_,_,_,_,_,A,u,ha,h₄,h₅,h₆⟩
  have p₄ := close_ancestor (y := -11) (x := 4) (N := witnessSeven) (by decide +kernel)
    ha h₄ (leaf_start (by decide +kernel) ha h₅ (by decide))
  have p₅ := close_ancestor (y := -10) (x := 5) (N := witnessSeven) (by decide +kernel)
    ha h₅ (leaf_start (by decide +kernel) ha h₄ (by decide))
  obtain ⟨p,hp⟩ := survives (v := -12) ha (by decide +kernel)
  have he : p = -11 ∨ p = -10 := by
    have h' : ∀ e ∈ witnessSeven.arcs, e.2 = -12 → e.1 = -11 ∨ e.1 = -10 :=
      by decide +kernel
    exact h' _ (ha.1 hp) rfl
  have p₆ : ReflTransGen (rel A) u (-12) := by
    rcases he with rfl|rfl
    · exact .tail p₄ hp
    exact .tail p₅ hp
  exact h₆ (p₆.trans (forced ha (by decide +kernel) (by decide +kernel)))

lemma no61 : ¬ witnessSeven.HasTriple 6 1 2 := by
  rintro ⟨_,_,_,_,_,_,A,u,ha,h₆,h₁,h₂⟩
  have p := close_ancestor (y := -2) (x := 1) (N := witnessSeven) (by decide +kernel)
    ha h₁ (leaf_start (by decide +kernel) ha h₆ (by decide))
  have p₅ := forced (x := -2) (y := -5) ha (by decide +kernel) (by decide +kernel)
  exact h₂ ((p.trans p₅).trans (forced ha (by decide +kernel) (by decide +kernel)))

lemma tswap {a b c : ℤ} (h : N.HasTriple a b c) : N.HasTriple b a c := by
  obtain ⟨ha,hb,hc,hx,hy,hz,A,v,hA,va,vb,vc⟩ := h
  exact ⟨ha.symm,hc,hb,hy,hx,hz,A,v,hA,vb,va,vc⟩

lemma visible_cert (N : Network) (r : ℤ → ℕ) (hr : ∀ e ∈ N.arcs, r e.1 < r e.2)
    (g c : ℤ) (S : Finset ℤ)
    (hg : g ∈ N.nodes) (hc : c ∈ N.leaves)
    (hs : ∀ e ∈ N.arcs, e.2 = c → e.1 = g)
    (ht : ∀ x ∈ N.leaves, x ≠ c → x ∈ S ∧ x ≠ N.root ∧ x ≠ g)
    (hi : ∀ x ∈ S, x ≠ N.root → ∃ e ∈ N.arcs, e.2 = x ∧ e.1 ∈ S ∧ e.1 ≠ g ∧ e.2 ≠ g) :
    N.visible g = {c} := by
  classical
  let E : Finset Arc := N.arcs.filter fun e => e.1 ≠ g ∧ e.2 ≠ g
  have path (x : ℤ) (hx : x ∈ S) : ReflTransGen (rel E) N.root x := by
    induction x using WellFounded.induction (measure r).wf with
    | h x ih =>
      rcases eq_or_ne x N.root with rfl|ne
      · exact .refl
      obtain ⟨⟨u,v⟩,he,e,hu,hn⟩ := hi _ hx ne
      change v = x at e
      subst v
      exact .tail (ih u (hr (u,x) he) hu) (mem_filter.mpr ⟨he,hn⟩)
  ext x
  rw [Network.visible, mem_filter,mem_singleton]
  constructor
  · rintro ⟨hx,_,hh⟩
    by_contra ne
    obtain ⟨h₁,h₂,h₃⟩ := ht x hx ne
    have nn : g ≠ N.root := by
      intro eq
      have p := path x h₁
      obtain ⟨y,hy,_⟩ := (ReflTransGen.cases_head p).resolve_left (Ne.symm h₂)
      exact (mem_filter.mp hy).2.1 eq.symm
    exact (hh.resolve_left nn |>.resolve_left (Ne.symm h₃))
      (TransGen.tail'_iff.mpr ((ReflTransGen.cases_tail (path x h₁)).resolve_left h₂))
  rintro rfl
  refine ⟨hc,hg,.inr (.inr ?_)⟩
  intro p
  obtain ⟨u,_,he⟩ := TransGen.tail'_iff.mp p
  exact (mem_filter.mp he).2.1 (hs (u,x) (mem_filter.mp he).1 rfl)

lemma visible4 : witnessSeven.visible (-11) = {4} := by
  apply visible_cert witnessSeven rankSeven orderSeven _ _
    {-1,-2,-3,-4,-5,-6,-7,-8,-9,-10,-12,0,1,2,3,5,6} <;> decide +kernel

lemma visible5 : witnessSeven.visible (-10) = {5} := by
  apply visible_cert witnessSeven rankSeven orderSeven _ _
    {-1,-2,-3,-4,-5,-6,-7,-8,-9,-11,-12,0,1,2,3,4,6} <;> decide +kernel

end Witness
end NearStackProof
