module

public import SampledNetwork.Hardwired

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j : X} {τ : V → ℕ}
namespace Network

variable [Fintype X] {C D : Finset X}


variable [DecidableEq X]

lemma mem_report : C ∈ N.report s ↔ C = univ ∨ C ∈ N.projectedClusters s univ := mem_insert

namespace binary

variable (h : N.binary)
include h

lemma report_iff (hs : N.legalSwitch s) :
    C ∈ N.report s ↔ C.Nonempty ∧ ∃ u, N.desc s univ u = C := by
  rw [mem_report,project_iff]
  constructor
  · rintro (rfl|⟨m,_,e⟩)
    · obtain ⟨i,_⟩ := h.visible h.root_solid
      exact ⟨⟨i,mem_univ _⟩,N.root,eq_univ_of_forall fun _ =>
        mem_desc.mpr ⟨mem_univ _,h.down_root hs _⟩⟩
    exact ⟨m,e⟩
  rintro ⟨m,e⟩
  by_cases eq : C = univ
  · exact .inl eq
  exact .inr ⟨m,eq,e⟩

omit [Fintype X] [DecidableEq X] in
lemma preferences (uv : N.Above u v) : ∃ s, N.legalSwitch s ∧
    (∀ y, N.Above u y → N.Down s u y) ∧ ∀ y, N.Above v y → N.Down s v y := by
  let want (x y z : V) := N.Above x y → x ≠ y → N.Above x z
  obtain ⟨d,hd⟩ := N.choose_switch
  have one (y : V) : ∃ z, N.retic y → N.arc z y ∧ want u y z ∧ want v y z := by
    by_cases b : N.Above v y ∧ v ≠ y
    · rcases b.1.cases_tail with eq|⟨z,e,a⟩
      · exact (b.2 eq.symm).elim
      exact ⟨z,fun _ => ⟨a,fun _ _ => uv.trans e,fun _ _ => e⟩⟩
    have no (z : V) : want v y z := fun e ne => (b ⟨e,ne⟩).elim
    by_cases a : N.Above u y ∧ u ≠ y
    · rcases a.1.cases_tail with eq|⟨z,e,g⟩
      · exact (a.2 eq.symm).elim
      exact ⟨z,fun _ => ⟨g,fun _ _ => e,no _⟩⟩
    exact ⟨d y,fun r => ⟨hd _ r,fun e ne => (a ⟨e,ne⟩).elim,no _⟩⟩
  choose s pick using one
  have all (x : V) (p : ∀ y, N.retic y → want x y (s y)) :
      ∀ y, N.Above x y → N.Down s x y := by
    intro y
    induction y using (measure (fun w => (univ.filter (N.Above · w)).card)).wf.induction with
    | h y ih =>
      intro e
      rcases e.cases_tail with eq|⟨z,g,b⟩
      · exact eq.symm ▸ ReflTransGen.refl
      rcases h.child_cases b with o|r
      · exact (ih _ (h.ancestry b) g).tail (legal_edge b o s)
      have a := (pick y r).1
      have ne : x ≠ y := by rintro rfl; exact h.no_return b g
      exact (ih _ (h.ancestry a) (p _ r e ne)).tail ⟨a,fun _ => rfl⟩
  exact ⟨s,fun _ r => (pick _ r).1,all _ (fun _ r => (pick _ r).2.1),
    all _ (fun _ r => (pick _ r).2.2)⟩

omit [DecidableEq X] in
lemma saturate (e : N.Above u v) :
    ∃ s, N.legalSwitch s ∧ N.desc s univ u = N.wired u ∧ N.desc s univ v = N.wired v := by
  obtain ⟨s,hs,a,b⟩ := h.preferences e
  have full (x : V) (f : ∀ y, N.Above x y → N.Down s x y) : N.desc s univ x = N.wired x :=
    Subset.antisymm (N.desc_subset _ _)
      (fun i m => mem_desc.mpr ⟨mem_univ i,f _ (mem_wired.mp m)⟩)
  exact ⟨s,hs,full _ a,full _ b⟩

lemma joint (a : N.arc u v) : ∃ s, N.legalSwitch s ∧ ∀ t, N.legalSwitch t →
    (∀ y ∈ N.block u, N.retic y → s y = t y) →
    N.wired u ∈ N.report t ∧ N.wired v ∈ N.report t := by
  obtain ⟨s,hs,f,g⟩ := h.saturate (.single a)
  refine ⟨s,hs,?_⟩
  intro t ht same
  have eq := h.desc_eq hs ht (S := univ) same
  refine ⟨(h.report_iff ht).mpr ⟨h.wired_nonempty _,u,eq.symm.trans f⟩,
    (h.report_iff ht).mpr ⟨h.wired_nonempty _,v,?_⟩⟩
  by_cases b : N.bridge u v
  · exact Subset.antisymm (N.desc_subset _ _)
      (fun i m => mem_desc.mpr ⟨mem_univ i,b.switched h ht (mem_wired.mp m)⟩)
  exact (h.desc_eq hs ht (x := v) (S := univ)
    (by rw [block_eq (nonbridge a b)]; exact same)).symm.trans g

lemma contained (ht : N.temporal τ) (nu : ¬N.retic u) (d : D ⊂ N.wired u)
    (q : N.cooccurs (N.wired u) D) :
    ∃ v, N.arc u v ∧ D ⊆ N.wired v := by
  obtain ⟨s,hs,cu,cd⟩ := q
  obtain ⟨_,w,f⟩ := (h.report_iff hs).mp cu
  obtain ⟨⟨i,m⟩,v,g⟩ := (h.report_iff hs).mp cd
  have fixed := h.fixed ht nu f
  have vi := (mem_desc.mp (show i ∈ N.desc s univ v from g.symm ▸ m)).2
  have ui := (mem_desc.mp (show i ∈ N.desc s univ u from fixed.symm ▸ d.1 m)).2
  have no : ¬ N.Down s v u := by
    intro e
    apply d.2
    rw [← g,← fixed]
    exact fun j hj => mem_desc.mpr ⟨mem_univ j,e.trans (mem_desc.mp hj).2⟩
  rcases ((h.comparable ui vi).resolve_right no).cases_head with eq|⟨x,b,a⟩
  · exact (no (eq ▸ ReflTransGen.refl)).elim
  exact ⟨x,b.1,le_trans (show D ⊆ N.wired v by rw [← g]; exact N.desc_subset _ _)
    (wires (down_above a))⟩

end binary
end Network

end

end SampledNetwork
