module

public import GhostTransfer.Display
public import GhostTransfer.General

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V]
variable (I : Input V S)

namespace Host

variable {W : Type} [Fintype W] [Fintype S] {N : Host W S}

theorem last_branch {z : W} (ok : N.Regular) (m : z ∈ N.nodes)
    (b : 2 ≤ (N.nexts z).card) :
    ∃ u, N.path z u ∧ 2 ≤ (N.nexts u).card ∧
      ∀ v, N.edge u v → (N.nexts v).card < 2 := by
  let C := N.nodes.filter fun w => N.path z w ∧ 2 ≤ (N.nexts w).card
  have h : z ∈ C := mem_filter.mpr ⟨m,.refl,b⟩
  obtain ⟨u,hu,big⟩ := C.exists_max_image N.day ⟨z,h⟩
  obtain ⟨_,hp,hb⟩ := mem_filter.mp hu
  refine ⟨u,hp,hb,?_⟩
  intro v e
  by_contra! f
  have mv : v ∈ C := mem_filter.mpr ⟨(ok.ends _ _ e).2,hp.tail e,f⟩
  exact not_lt_of_ge (big v mv) (ok.dates _ _ e)

theorem last_edge (ok : N.Regular) {u v : W} (e : N.edge u v) (small : (N.nexts v).card < 2) :
    ∃ s t, N.path v (N.tip s) ∧ N.edge t (N.tip s) ∧
      ((t = u ∧ v = N.tip s) ∨ (t = v ∧ v ≠ u)) := by
  by_cases h : ∃ s, v = N.tip s
  · obtain ⟨s,rfl⟩ := h
    exact ⟨s,u,.refl,e,.inl ⟨rfl,rfl⟩⟩
  have nt : ∀ s, v ≠ N.tip s := fun s eq => h ⟨s,eq⟩
  have np : v ≠ N.plant := by
    rintro rfl
    have : u ∈ N.prev N.plant := mem_filter.mpr ⟨mem_univ _,e⟩
    rw [ok.root.2] at this
    exact notMem_empty _ this
  rcases ok.internal v (ok.ends _ _ e).2 np nt with ⟨_,bad⟩|⟨_,s,eq⟩
  · exact (not_le.mpr small bad).elim
  have child : N.tip s ∈ N.nexts v := eq.symm ▸ mem_singleton_self _
  have c := (mem_filter.mp child).2
  have ne : v ≠ u := by
    rintro rfl
    exact lt_irrefl _ (ok.dates _ _ e)
  exact ⟨s,v,.single c,c,.inr ⟨rfl,ne⟩⟩

/-- `lem:terminal` A branching vertex in a simple network with terminal hybrids reaches distinct species. -/
theorem two_species (N : Host W S) (ok : N.Regular) {z : W} (m : z ∈ N.nodes)
    (b : 2 ≤ (N.nexts z).card) :
    ∃ s t, N.path z (N.tip s) ∧ N.path z (N.tip t) ∧ s ≠ t := by
  obtain ⟨u,hp,hb,low⟩ := last_branch ok m b
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hb
  have ex := (mem_filter.mp hx).2
  have ey := (mem_filter.mp hy).2
  obtain ⟨s,v,px,gx,mx⟩ := last_edge ok ex (low x ex)
  obtain ⟨t,w,py,gy,my⟩ := last_edge ok ey (low y ey)
  refine ⟨s,t,(hp.tail ex).trans px,(hp.tail ey).trans py,?_⟩
  rintro rfl
  have same : v = w := Finset.card_le_one.mp (le_of_eq (ok.tips s).2.1)
    v (mem_filter.mpr ⟨mem_univ _,gx⟩) w (mem_filter.mpr ⟨mem_univ _,gy⟩)
  apply ne
  rcases mx with ⟨a,b⟩|⟨a,b⟩ <;> rcases my with ⟨c,d⟩|⟨c,d⟩
  · exact b.trans d.symm
  · exact (d (c.symm.trans (same.symm.trans a))).elim
  · exact (b (a.symm.trans (same.trans c))).elim
  · exact a.symm.trans (same.trans c)

end Host

variable [Fintype S]

/-- `lem:necessary` Exact support forces diversity at every speciation in a simple host with terminal hybrids. -/
theorem need_diversity (h : Realizable I) : Diverse I := by
  obtain ⟨W,fin,N,μ,γ,L,ok,rec,exact'⟩ := h
  intro u hu
  obtain ⟨z,v,w,hz,_,_,x,y,hx,hy,ne,_⟩ := rec.specs u hu
  have b : 2 ≤ (N.nexts z).card := one_lt_card.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,y,mem_filter.mpr ⟨mem_univ _,hy⟩,ne⟩
  obtain ⟨s,t,hs,ht,d⟩ := Host.two_species N ok (ok.ends _ _ hx).1 b
  refine ⟨s,t,(exact' u s).mp ?_,(exact' u t).mp ?_,d⟩
  · rw [hz,finish]
    exact hs
  · rw [hz,finish]
    exact ht

variable [DecidableEq S]

/-- `thm:construct` A sketch yields an exact-support simple host of excess at most the gene-copy surplus. -/
theorem simple_extension (hs : 2 ≤ Fintype.card S) (h : Safe I) (d : Diverse I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card ≤ (shared I).card ∧
      A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  obtain ⟨A⟩ := sketch_exists I hs
  exact ⟨A,A.regular hs,A.dated d h,A.exact_support d,
    A.rank_bound.1,A.rank_bound.2.2⟩

/-- `thm:criterion` A simple terminal host with exact supports exists exactly for safe and diverse inputs. -/
theorem simple_iff (hs : 2 ≤ Fintype.card S) :
    Realizable I ↔ Safe I ∧ Diverse I := by
  constructor
  · intro p
    refine ⟨?_,need_diversity I p⟩
    obtain ⟨W,fin,N,μ,γ,L,_,r,_⟩ := p
    exact leaf_safe I N μ r.leaves (fun _ _ e => (r.vertical _ _ e).1) (fun _ e => (r.crosses _ e).1)
  · rintro ⟨h,d⟩
    obtain ⟨A,ok,r,f,_⟩ := simple_extension I hs h d
    exact ⟨Site A.height V S,inferInstance,A.host,A.image,geneTime I,A.incoming,ok,r,f⟩

omit [Fintype S] [DecidableEq S] in
/-- `lem:obsafe` Disjoint transfer supports imply safety at transferred leaves. -/
theorem observed_safe (H : Observed I) : Safe I := by
  intro v t l p
  exact H.transfer v t _ ⟨p,v,l,.refl,rfl⟩

omit [Fintype S] [DecidableEq S] in
/-- `lem:observed` Disjoint child supports at each speciation imply diversity. -/
theorem observed_diverse (H : Observed I) : Diverse I := by
  intro u hu
  obtain ⟨v,w,hv,hp,hw,hq,sep⟩ := H.speciation u hu
  have ev : VEdge I u v := ⟨hv,hp,spec_children_vertical I hu hp⟩
  have ew : VEdge I u w := ⟨hw,hq,spec_children_vertical I hu hq⟩
  obtain ⟨s,hs⟩ := support_nonempty I v
  obtain ⟨t,ht⟩ := support_nonempty I w
  refine ⟨s,t,support_mono I (.single ev) hs,support_mono I (.single ew) ht,?_⟩
  exact fun e => sep s ⟨hs,e.symm ▸ ht⟩

/-- `cor:observed` Every observed HGT input has a simple dated host with exact supports. -/
theorem observed_simple (H : Observed I) :
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card ≤ (shared I).card ∧
      A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  exact simple_extension I (observed_species_count I H) (observed_safe I H) (observed_diverse I H)

end
end GhostTransfer
