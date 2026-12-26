import NelpPairs.Observe
import NelpPairs.Expand

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

structure Cut (N : Network n m) (v w : Vert n) : Prop where
  nonroot : v ≠ N.graph.root
  edge : arc N.graph v w
  out : ∀ j, arc N.graph v j → j = w

variable {N : Network n m}

lemma Cut.wv (h : Cut N v w) : w ≠ v := by
  intro e
  exact N.acyclic v (.single (e ▸ h.edge))

lemma Cut.label (h : Cut N v w) (i : Fin m) : N.labels i ≠ v :=
  fun e => (leaf N i).2 w (e.symm ▸ h.edge)

lemma Cut.delete (h : Cut N v w) (j : Fin m) :
    N.labels j ∈ (collapse N.graph v w).vertices :=
  Finset.mem_erase.mpr ⟨h.label j,(leaf N j).1⟩

lemma pathFrom (h : TransGen (arc G) u x) : ∃ p, follows G u x p ∧ p ≠ [] := by
  induction h with
  | single e =>
    obtain ⟨l,hl⟩ := e
    exact ⟨[_],consPath.mpr ⟨rfl,hl,by simp⟩,by simp⟩
  | tail _ e ih =>
    obtain ⟨p,hp,_⟩ := ih
    obtain ⟨l,hl⟩ := e
    exact ⟨p ++ [_],appendPath hp (consPath.mpr ⟨rfl,hl,by simp⟩),by simp⟩

lemma Cut.arcEnds (h : Cut N v w) (hx : arc (collapse N.graph v w) u x) :
    u ∈ (collapse N.graph v w).vertices ∧ x ∈ (collapse N.graph v w).vertices := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨nu,nx,e⟩ := stepCases ha
  have caps : u ∈ N.graph.vertices ∧ x ∈ N.graph.vertices := by
    rcases e with k|⟨rfl,b,hb,_⟩
    · exact N.arcEndpoints _ _ ⟨a,k⟩
    exact ⟨(N.arcEndpoints _ _ ⟨b,hb⟩).1, (N.arcEndpoints _ _ h.edge).2⟩
  exact ⟨Finset.mem_erase.mpr ⟨nu,caps.1⟩,Finset.mem_erase.mpr ⟨nx,caps.2⟩⟩

lemma Cut.sink (h : Cut N v w) (ne : u ≠ v) :
    Sink (collapse N.graph v w) u ↔ Sink N.graph u := by
  constructor
  · rintro s a ⟨l,hl⟩
    by_cases eq : a = v
    · subst a
      obtain ⟨b,hb⟩ := h.edge
      exact s w ⟨_,combined ne h.wv hl hb⟩
    exact s a ⟨_,unchanged _ _ _ ne eq hl⟩
  rintro s a ⟨l,hl⟩
  rcases (stepCases hl).2.2 with t|⟨_,b,hb,_⟩
  · exact s a ⟨_,t⟩
  exact s v ⟨_,hb⟩

noncomputable def Cut.network (h : Cut N v w) : Network n m where
  graph := collapse N.graph v w
  labels := N.labels
  rooted := by
    refine ⟨Finset.mem_erase.mpr ⟨Ne.symm h.nonroot,N.rooted.1⟩,?_⟩
    intro a ha
    obtain ⟨na,ma⟩ := Finset.mem_erase.mp ha
    obtain ⟨p,hp⟩ := N.rooted.2 a ma
    obtain ⟨q,hq,_⟩ := compress h.out (Ne.symm h.nonroot) na hp
    exact ⟨q,hq⟩
  acyclic := by
    intro i t
    obtain ⟨p,hp,ne⟩ := pathFrom t
    obtain ⟨q,hq,f⟩ := expand hp
    exact N.acyclic i (reach hq (by intro e; subst q; cases f; contradiction))
  noIncomingRoot := by
    rintro a ⟨l,hg⟩
    rcases (stepCases hg).2.2 with e|⟨eq,_⟩
    · exact N.noIncomingRoot a ⟨_,e⟩
    exact N.noIncomingRoot v (eq.symm ▸ h.edge)
  arcEndpoints := fun _ _ => h.arcEnds
  positive := by
    intro i j l hl
    rcases (stepCases hl).2.2 with e|⟨_,b,hb,c,hc,rfl⟩
    · exact N.positive _ _ _ e
    exact add_pos (N.positive _ _ _ hb) (N.positive _ _ _ hc)
  leaves := by
    intro i
    constructor
    · rintro ⟨hi,si⟩
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp hi
      exact (N.leaves _).mp ⟨m,(h.sink ne).mp si⟩
    rintro ⟨j,rfl⟩
    exact ⟨h.delete j,(h.sink (h.label j)).mpr (leaf N j).2⟩

lemma Cut.step (h : Cut N v w) : Suppress N.graph h.network.graph :=
  ⟨v,w,(N.arcEndpoints v w h.edge).1,h.nonroot,h.edge,h.out,rfl⟩

lemma Cut.nelp (h : Cut N v w) (hn : Nelp N) : Nelp h.network := by
  intro i j p q hp hq e
  obtain ⟨a,ha,fa⟩ := expand hp
  obtain ⟨b,hb,fb⟩ := expand hq
  have k := hn i j a b ha hb (fa.len.trans (e.trans fb.len.symm))
  subst b
  exact fa.unique fb

end NelpPairs.Trace
