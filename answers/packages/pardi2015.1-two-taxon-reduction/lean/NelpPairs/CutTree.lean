import NelpPairs.Cut

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

variable {N : Network n m}

lemma treePred (h : TreeTopology N) (a : arc N.graph u x)
    (b : arc N.graph y x) : u = y := by
  have nr : x ≠ N.graph.root := by
    rintro rfl
    exact N.noIncomingRoot u a
  exact (h x (N.arcEndpoints _ _ a).2 nr).unique a b

lemma Cut.parentEq (c : Cut N v w)
    (a : arc c.network.graph u x) :
    arc N.graph u x ∨ (x = w ∧ arc N.graph u v) := by
  obtain ⟨l,hl⟩ := a
  rcases (stepCases (G := N.graph) (v := v) (w := w) hl).2.2 with e|⟨eq,b,hb,_⟩
  · exact .inl ⟨l,e⟩
  exact .inr ⟨eq,b,hb⟩

lemma Cut.tree (c : Cut N v w) (h : TreeTopology N) : TreeTopology c.network := by
  intro x hx nx
  obtain ⟨e,_,hm⟩ := parent c.network hx nx
  have a : arc c.network.graph e.1 x := ⟨_,hm⟩
  refine ⟨e.1,a,?_⟩
  intro j b
  have ne := (Finset.mem_erase.mp (c.arcEnds b).1).1
  have nv := (Finset.mem_erase.mp (c.arcEnds a).1).1
  rcases c.parentEq a with i|⟨eq,i⟩ <;> rcases c.parentEq b with k|⟨ek,k⟩
  · exact treePred h k i
  · rw [ek] at i
    exact (nv (treePred h i c.edge)).elim
  · rw [eq] at k
    exact (ne (treePred h k c.edge)).elim
  exact treePred h k i

def ForkCode (G : Graph n) (x y : Vert n) (a b d : ℝ) : Prop :=
  ∃ z p q r, follows G G.root z p ∧ follows G z x q ∧ follows G z y r ∧
    (∀ e ∈ q, ∀ f ∈ r, e.2.2 ≠ f.2.2) ∧
    a = pathLength p ∧ b = pathLength q ∧ d = pathLength r

lemma forkIff (N : Network n m) (i j : Fin m) (a b d : ℝ) :
    PairDisplay N i j a b d ↔ ForkCode N.graph (N.labels i) (N.labels j) a b d := by
  constructor
  · rintro ⟨p,q,hp,hq,h,rfl,rfl,rfl⟩
    obtain ⟨z,t,x,y,u,l,r,rfl,rfl,dis⟩ := decompose N.acyclic hp hq h
    have k := (joinFork N.acyclic u l r dis).2
    exact ⟨z,_,_,_,u,l,r,dis,k,by rw [k,lengthAppend]; ring,by rw [k,lengthAppend]; ring⟩
  rintro ⟨z,p,q,r,hp,hq,hr,dis,rfl,rfl,rfl⟩
  obtain ⟨h,k⟩ := joinFork N.acyclic hp hq hr dis
  exact ⟨_,_,appendPath hp hq,appendPath hp hr,h,k.symm,
    by rw [lengthAppend]; ring,by rw [lengthAppend]; ring⟩

lemma Cut.noFork (c : Cut N v w) {i j : Fin m}
    (a : follows N.graph z (N.labels i) p) (b : follows N.graph z (N.labels j) q)
    (e : ∀ s ∈ p, ∀ t ∈ q, s.2.2 ≠ t.2.2) : z ≠ v := by
  rintro rfl
  cases p with
  | nil => exact c.label i (nilPath.mp a).symm
  | cons s p =>
    cases q with
    | nil => exact c.label j (nilPath.mp b).symm
    | cons t q =>
      obtain ⟨u,l,x⟩ := s
      obtain ⟨v,r,y⟩ := t
      obtain ⟨rfl,hl,_⟩ := consPath.mp a
      obtain ⟨rfl,hr,_⟩ := consPath.mp b
      exact e _ List.mem_cons_self _ List.mem_cons_self
        ((c.out x ⟨_,hl⟩).trans (c.out y ⟨_,hr⟩).symm)

lemma Cut.obs (c : Cut N v w) (i j : Fin m) (a b d : ℝ) :
    PairDisplay c.network i j a b d ↔ PairDisplay N i j a b d := by
  rw [forkIff,forkIff]
  constructor
  · rintro ⟨z,p,q,r,hp,hq,hr,dis,rfl,rfl,rfl⟩
    obtain ⟨s,hs,fp⟩ := expand hp
    obtain ⟨t,ht,fq⟩ := expand hq
    obtain ⟨u,hu,fr⟩ := expand hr
    exact ⟨z,_,_,_,hs,ht,hu,(fq.disjoint fr).mpr dis,fp.len.symm,fq.len.symm,fr.len.symm⟩
  rintro ⟨z,p,q,r,hp,hq,hr,dis,rfl,rfl,rfl⟩
  have nz := c.noFork hq hr dis
  obtain ⟨s,hs,fp⟩ := compress c.out (Ne.symm c.nonroot) nz hp
  obtain ⟨t,ht,fq⟩ := compress c.out nz (c.label i) hq
  obtain ⟨u,hu,fr⟩ := compress c.out nz (c.label j) hr
  exact ⟨z,_,_,_,hs,ht,hu,(fq.disjoint fr).mp dis,fp.len,fq.len,fr.len⟩

end NelpPairs.Trace
