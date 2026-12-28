module

public import SampledNetwork.Stems

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j k l d : X} {τ : V → ℕ}
open Network

namespace Frontier
variable {F : Frontier N S} {h r : V}


structure Two (F : Frontier N S) (i j : X) (p : V) : Prop where
  iS : i ∈ S
  jS : j ∈ S
  ij : i ≠ j
  pi : N.arc p (F.tip i)
  pj : N.arc p (F.tip j)

structure Bent (F : Frontier N S) (i j : X) (p q h : V) : Prop where
  iS : i ∈ S
  jS : j ∈ S
  ij : i ≠ j
  pq : p ≠ q
  r : N.retic h
  ph : N.arc p h
  qh : N.arc q h
  hi : N.arc h (F.tip i)
  pj : N.arc p (F.tip j)

structure Fan (F : Frontier N S) (i j k : X) (p q h : V) : Prop extends F.Bent i j p q h where
  kS : k ∈ S
  ik : i ≠ k
  jk : j ≠ k
  qk : N.arc q (F.tip k)

lemma Fan.flip (C : F.Fan i j k p q h) : F.Fan i k j q p h :=
  ⟨⟨C.iS,C.kS,C.ik,C.pq.symm,C.r,C.qh,C.ph,C.hi,C.qk⟩,C.jS,C.ij,C.jk.symm,C.pj⟩

lemma two_parents (n : N.retic h) (a : N.arc p h) :
    ∃ q, p ≠ q ∧ N.arc q h := by
  obtain ⟨u,v,ne,pa⟩ := parents n
  rcases (pa _).mp a with rfl|rfl
  · exact ⟨v,ne,(pa _).mpr (.inr rfl)⟩
  exact ⟨u,ne.symm,(pa _).mpr (.inl rfl)⟩

lemma Bent.chosen (C : F.Bent i j p q h) (hs : N.legalSwitch s) :
    s h = p ∨ s h = q := by
  obtain ⟨u,v,_,pa⟩ := parents C.r
  have := (pa _).mp C.ph
  have := (pa _).mp C.qh
  have := (pa _).mp (hs _ C.r)
  have ne := C.pq
  grind

lemma other (hn : N.binaryTreeChild) (a : N.arc p v) (b : N.arc p w) (ne : v ≠ w) :
    N.outdegree p = 2 ∧ ∀ u, N.arc p u → u = v ∨ u = w := by
  have two : N.outdegree p = 2 := by
    by_cases root : p = N.root
    · exact root.symm ▸ hn.core.root_out
    exact ((hn.core.degrees root (positive_out a)).resolve_right fun z => ne (one_ch z.2 a b)).2
  obtain ⟨z,_,_,e⟩ := hn.fork two a
  obtain rfl := (e w b).resolve_left ne.symm
  exact ⟨two,e⟩

lemma Two.which (C : F.Two i j p) (a : N.arc p v) : v = F.tip i ∨ v = F.tip j :=
  (other F.net C.pi C.pj (fun e => C.ij (F.inj C.iS C.jS e))).2 _ a

lemma Bent.which (C : F.Bent i j p q h) (a : N.arc p v) : v = h ∨ v = F.tip j :=
  (other F.net C.ph C.pj (fun e =>
    (F.not_tip (F.closed C.hi (F.here C.iS)) C.r).2 _ C.jS e.symm)).2 _ a

inductive Role (F : Frontier N S) (i : X) : Prop where
  | cherry {j : X} {p : V} : F.Two i j p → F.Role i
  | center {j k : X} {p q h : V} : F.Fan i j k p q h → F.Role i
  | side {j : X} {p q h : V} : F.Bent j i p q h → F.Role i

lemma classify (F : Frontier N S) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (pairs : F.HasPartner i) : F.Role i := by
  obtain ⟨p,a⟩ := F.parent hi hj ij
  by_cases r : N.retic p
  · obtain ⟨u,v,ne,pa⟩ := parents r
    have pu := (pa _).mpr (.inl rfl)
    have pv := (pa _).mpr (.inr rfl)
    obtain ⟨b,hb,ib,ub⟩ := F.hybrid_side hi pairs r a pu
    obtain ⟨c,hc,ic,vc⟩ := F.hybrid_side hi pairs r a pv
    have bc : b ≠ c := by rintro rfl; exact ne (F.pinned hb ub vc)
    exact .center (j := b) (k := c) (p := u) (q := v) (h := p)
      ⟨⟨hi,hb,ib,ne,r,pu,pv,a,ub⟩,hc,ic,bc,vc⟩
  have two : N.outdegree p = 2 := by
    by_cases eq : p = N.root
    · exact eq.symm ▸ F.net.core.root_out
    exact ((F.net.core.degrees eq (positive_out a)).resolve_right (fun x => r x.1)).2
  obtain ⟨u,ne,b,_⟩ := F.net.fork two a
  have hp := F.under a (F.here hi)
  have hu := (F.full hp.1 hp.2).2 _ b
  have outside := F.no_sibling hi a b ne
  rcases F.net.core.child_cases b with one|n
  · obtain ⟨k,hk,rfl⟩ := F.force_leaf pairs hu one a (fun d => outside (.single d))
      (fun s _ => ⟨F.direct hi a s,.single (legal_edge b one s)⟩) outside
    exact .cherry (j := k) (p := p) ⟨hi,hk,by rintro rfl; exact ne rfl,a,b⟩
  obtain ⟨q,nq,c⟩ := two_parents n b
  have hh := F.not_tip hu n
  obtain ⟨v,uv,one⟩ := F.net.tree_child (F.full hh.1 hh.2).1
  have hv := (F.full hh.1 hh.2).2 _ uv
  have safe : ¬ N.arc v u := fun e => F.net.core.no_return uv (.single e)
  obtain ⟨k,hk,rfl⟩ := F.force_leaf pairs hv one b safe
    (fun s eq => ⟨F.direct hi a s,.head ⟨b,fun _ => eq⟩ (.single (legal_edge uv one s))⟩)
    (fun e => outside (.head uv e))
  have ki : k ≠ i := by rintro rfl; exact outside (.single uv)
  exact .side (j := k) (p := p) (q := q) (h := u) ⟨hk,hi,ki,nq,n,b,c,uv,a⟩

def bottom (F : Frontier N S) :=
  (∃ i j p, F.Two i j p) ∨ (∃ i j k p q h, F.Fan i j k p q h)

lemma latest_child (F : Frontier N S) (hu : F.internal u) (a : N.arc u v)
    (o : N.indegree v = 1) (latest : ∀ v, F.internal v → F.time v ≤ F.time u) :
    ∃ i ∈ S, F.tip i = v :=
  F.point ((F.full hu.1 hu.2).2 _ a) fun hv => not_le.mpr (F.sync.step a o) (latest _ hv)

lemma latest_hybrid (F : Frontier N S) (hh : F.internal h) (n : N.retic h)
    (latest : ∀ v, F.internal v → F.time v ≤ F.time h) : F.bottom := by
  obtain ⟨u,a,one⟩ := F.net.tree_child (F.full hh.1 hh.2).1
  obtain ⟨i,hi,rfl⟩ := F.latest_child hh a one latest
  obtain ⟨p,q,pq,pa⟩ := parents n
  have ph := (pa _).mpr (.inl rfl)
  have qh := (pa _).mpr (.inr rfl)
  have side (v : V) (vh : N.arc v h) : ∃ j ∈ S, i ≠ j ∧ N.arc v (F.tip j) := by
    obtain ⟨w,b,o,_⟩ := F.sister n vh
    obtain ⟨j,hj,rfl⟩ := F.latest_child (F.under vh hh.1) b o
      (by rw [F.sync.flat vh n]; exact latest)
    exact ⟨j,hj,fun e => F.net.core.arc_ne vh (F.pinned hi (e.symm ▸ b) a),b⟩
  obtain ⟨j,hj,ij,b⟩ := side _ ph
  obtain ⟨k,hk,ik,c⟩ := side _ qh
  have jk : j ≠ k := by rintro rfl; exact pq (F.pinned hj b c)
  exact .inr ⟨i,j,k,p,q,h,⟨hi,hj,ij,pq,n,ph,qh,a,b⟩,hk,ik,jk,c⟩

lemma latest (F : Frontier N S) (ex : ∃ u, F.internal u) : F.bottom := by
  obtain ⟨v,hv⟩ := ex
  obtain ⟨u,hu,mx⟩ := (F.U.filter F.internal).exists_max_image F.time
    ⟨v,mem_filter.mpr ⟨hv.1,hv⟩⟩
  have hu := (mem_filter.mp hu).2
  have late (w : V) (hw : F.internal w) := mx _ (mem_filter.mpr ⟨hw.1,hw⟩)
  by_cases n : N.retic u
  · exact F.latest_hybrid hu n late
  obtain ⟨pos,full⟩ := F.full hu.1 hu.2
  have two : N.outdegree u = 2 := by
    by_cases eq : u = N.root
    · exact eq.symm ▸ F.net.core.root_out
    exact ((F.net.core.degrees eq pos).resolve_right (fun x => n x.1)).2
  obtain ⟨v,a,one⟩ := F.net.tree_child pos
  obtain ⟨w,ne,b,_⟩ := F.net.fork two a
  rcases F.net.core.child_cases b with o|r
  · obtain ⟨i,hi,rfl⟩ := F.latest_child hu a one late
    obtain ⟨j,hj,rfl⟩ := F.latest_child hu b o late
    exact .inl ⟨i,j,u,hi,hj,by rintro rfl; exact ne rfl,a,b⟩
  exact F.latest_hybrid (F.not_tip (full _ b) r) r (by rw [← F.sync.flat b r]; exact late)

end Frontier

end

end SampledNetwork
