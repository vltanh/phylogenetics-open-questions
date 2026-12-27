module

public import CuttableEncoding.Transport
public import CuttableEncoding.Complete

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V W X : Type} {K : Graph V} {J : Graph W} {l : X ↪ V} {k : X ↪ W} {L : ℕ}
  {d : X → X → ℕ} {a b : X} {v : V} {S : Finset X}

lemma marked_lt {R : V → V → Prop} (h : CoreBinary K.Adj l)
    (sub : ∀ i, R v i → K.Adj v i) (deg : Degree R v 3) : ¬ Marked l v := by
  rintro hm
  obtain ⟨s,hs,hc⟩ := deg
  obtain ⟨t,ht,ha⟩ := h.2.2.1 _ hm
  have hst : s ⊆ t := fun i hi => (ht i).mpr (sub i ((hs i).mp hi))
  have := Finset.card_le_card hst
  omega

lemma free_degree (hL : 2 ≤ L) (h : CoreBinary K.Adj l) (hn : ¬ Marked l v) :
    Degree (forest K l L).Adj v 3 := by
  obtain ⟨s,hs,hc⟩ := h.2.2.2 _ hn
  exact ⟨s,fun i => (hs i).trans ⟨unmarked_edge hL h hn,fun e => e.1⟩,hc⟩

lemma thin_forest (hL : 2 ≤ L) (h : CoreBinary K.Adj l) : Thin (forest K l L) := by
  intro v i j k hi hj hk ij ik jk
  apply free_degree hL h
  intro hv
  rcases degree_two (h.2.2.1 _ hv) hi.1 hj.1 ij hk.1 with e|e
  · exact ik e.symm
  exact jk e.symm

lemma full_no_endpoint (h : CoreBinary K.Adj l) (all : ∀ v, Marked l v)
    (he : Endpoint K.Adj l L v) : False := by
  classical
  obtain ⟨s,hs,hc⟩ := h.2.2.1 _ (all v)
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
  exact hij (degree_one (endpoint_degree he)
    ⟨(hs i).mp (by simp),all i⟩ ⟨(hs j).mp (by simp),all j⟩)

lemma full_transfer (hL : 2 ≤ L) (p : Data K l d) (q : Data J k d)
    (h : ForestPromise J.Adj k L d) (all : ∀ v, Marked l v) :
    ∀ w, Marked k w := by
  rcases h with h|⟨_,cover⟩
  · exact h
  intro w
  by_contra hn
  obtain ⟨a,ha,_⟩ := cover.1 w (free_degree hL q.core hn)
  exact full_no_endpoint p.core all (q.boundary p (ha 0))

lemma full_iso (p : Data K l d) (q : Data J k d) (all : ∀ v, Marked l v)
    (all' : ∀ w, Marked k w) : SameCore K.Adj J.Adj l k := by
  let f := Equiv.ofBijective l ⟨l.injective,all⟩
  let g := Equiv.ofBijective k ⟨k.injective,all'⟩
  have h (x : X) : (f.symm.trans g) (l x) = k x := by
    change g (f.symm (f x)) = g x
    simp
  refine ⟨f.symm.trans g,?_,h⟩
  intro u v
  obtain ⟨a,rfl⟩ := all u
  obtain ⟨b,rfl⟩ := all v
  rw [h,h]
  exact p.labels q a b

structure Survey (K : Graph V) (l : X ↪ V) (d : X → X → ℕ) (L : ℕ) (S : Finset X) :
    Prop extends Data K l d where
  acy : (forest K l L).IsAcyclic
  cover : Covers K.Adj l L d
  terminals : ∀ x, x ∈ S ↔ Endpoint K.Adj l L (l x)

lemma Survey.frame (p : Survey K l d L S) (hL : 2 ≤ L) : Frame (forest K l L) l S :=
  ⟨p.acy,thin_forest hL p.core,fun x hx => endpoint_tip hL p.core ((p.terminals x).mp hx)⟩

lemma seen_eligible [Fintype V] [Fintype W] [Fintype X]
    (p : Data K l d) (q : Data J k d) (hL : 2 ≤ L)
    (h : Eligible K.Adj l L (l a) (l b) (d a b)) :
    Seen (forest K l L) l (forest J k L) k a b := by
  obtain ⟨ra,ea⟩ := forest_short hL p h
  obtain ⟨rb,eb⟩ := forest_short hL q (p.eligible q h)
  exact ⟨ra,rb,ea.trans eb.symm⟩

lemma Survey.witness [Fintype V] [Fintype W] [Fintype X]
    (p : Survey K l d L S) (q : Data J k d) (hL : 2 ≤ L)
    (hv : Degree (forest K l L).Adj v 3) :
    ∃ a b c, Trio (forest K l L) l S v a b c ∧
      Seen (forest K l L) l (forest J k L) k a b ∧
      Seen (forest K l L) l (forest J k L) k a c ∧
      Seen (forest K l L) l (forest J k L) k b c := by
  obtain ⟨tri,ht,h⟩ := p.cover.1 v hv
  have sub (i) := (p.terminals (tri i)).mpr (ht i)
  have hn (i) : v ≠ l (tri i) := fun e =>
    marked_lt p.core (fun _ h => h.1) hv ⟨_,e.symm⟩
  have bet (i j) (ne : i ≠ j) :
      (forest K l L).Reachable v (l (tri i)) ∧ (forest K l L).Reachable v (l (tri j)) ∧
      (forest K l L).dist (l (tri i)) (l (tri j)) =
      (forest K l L).dist v (l (tri i)) + (forest K l L).dist v (l (tri j)) := by
    obtain ⟨_,w,hw,hv⟩ := h i j ne
    exact path_between p.acy hw hv
  obtain ⟨r0,r1,e01⟩ := bet 0 1 (by decide)
  obtain ⟨_,r2,e02⟩ := bet 0 2 (by decide)
  obtain ⟨_,_,e12⟩ := bet 1 2 (by decide)
  exact ⟨tri 0,tri 1,tri 2,⟨⟨r0,r1,r2,hn 0,hn 1,hn 2,e01,e02,e12⟩,sub 0,sub 1,sub 2⟩,
    seen_eligible p.toData q hL (h 0 1 (by decide)).1,
    seen_eligible p.toData q hL (h 0 2 (by decide)).1,
    seen_eligible p.toData q hL (h 1 2 (by decide)).1⟩

lemma Survey.supported [Fintype V] [Fintype W] [Fintype X]
    (p : Survey K l d L S) (q : Data J k d) (hL : 2 ≤ L) :
    Supported (forest K l L) l (forest J k L) k S := by
  classical
  have f := p.frame hL
  have cov := fun {v} (h : Degree (forest K l L).Adj v 3) => p.witness q hL h
  refine ⟨f,?_,fun _ _ _ _ t => cov (t.degree f.small)⟩
  intro a ha b hb ab rab
  by_cases third : ∃ c ∈ S, (forest K l L).Reachable (l a) (l c) ∧ c ≠ a ∧ c ≠ b
  · obtain ⟨c,hc,rac,ca,cb⟩ := third
    obtain ⟨v,t⟩ := frame_trio f ha hb hc ab ca.symm cb.symm rab rac
    let T := Finset.univ.filter (fun v => ∃ i j, Trio (forest K l L) l S v a i j)
    have hv : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,c,t⟩
    obtain ⟨u,hu,hm⟩ := Finset.exists_min_image T
      (fun w => (forest K l L).dist w (l a)) ⟨v,hv⟩
    obtain ⟨x,y,h⟩ := (Finset.mem_filter.mp hu).2
    have lone : Alone (forest K l L) l S u a := by
      apply alone_of_lower f h
      exact fun _ i j t => hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,j,t⟩)
    obtain ⟨i,j,z,m,ij,_,jz⟩ := cov (h.degree f.small)
    rcases lone.member h.ra h.va f m with e|e|e
    · subst i; exact ⟨j,m.hb,m.diff,ij⟩
    · subst j; exact ⟨i,m.ha,m.diff.symm,ij.symm⟩
    · subst z; exact ⟨j,m.hb,m.turn.diff.symm,jz.symm⟩
  refine ⟨b,hb,ab,seen_eligible p.toData q hL (p.cover.2.1 a b ab ((p.terminals a).mp ha)
    ((p.terminals b).mp hb) (reach_iff.mpr rab) ?_)⟩
  intro c hc r
  by_contra bad
  exact third ⟨c,(p.terminals c).mpr hc,reach_iff.mp r,fun e => bad (Or.inl e),
    fun e => bad (Or.inr e)⟩

end CuttableEncodingProof
