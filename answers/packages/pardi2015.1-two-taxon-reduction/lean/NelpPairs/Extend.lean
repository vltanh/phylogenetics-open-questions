import NelpPairs.Forks
import NelpPairs.Disjoint

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

variable {N : Network n m}

lemma leaf (N : Network n m) (i : Fin m) :
    N.labels i ∈ N.graph.vertices ∧ Sink N.graph (N.labels i) :=
  (N.leaves _).mpr ⟨i,rfl⟩

lemma edgeValid (hp : follows G u v p) {e : Step n} (he : e ∈ p) :
    e.2.1 ∈ G.weights e.1 e.2.2 := by
  induction p generalizing u with
  | nil => contradiction
  | cons e' p ih =>
    obtain ⟨a,l,b⟩ := e'
    obtain ⟨_,m,t⟩ := consPath.mp hp
    rcases List.mem_cons.mp he with rfl|h
    · exact m
    exact ih t h

lemma parent (N : Network n m) (hv : v ∈ N.graph.vertices) (ne : v ≠ N.graph.root) :
    ∃ e : Step n, e.2.2 = v ∧ e.2.1 ∈ N.graph.weights e.1 v := by
  obtain ⟨p,hp⟩ := N.rooted.2 v hv
  cases p using List.reverseRecOn with
  | nil => exact (ne (nilPath.mp hp).symm).elim
  | append_singleton p e =>
    obtain ⟨_,h,t⟩ := lastPath hp
    subst v
    exact ⟨e,rfl,h⟩

def chosen (f : Vert n → Step n) (p : WeightedPath n) : Prop :=
  ∀ e ∈ p, f e.2.2 = e

lemma selection {i j : Fin m} (hp : follows N.graph N.graph.root (N.labels i) p)
    (hq : follows N.graph N.graph.root (N.labels j) q) (h : compatible p q) :
    ∃ f : Vert n → Step n, chosen f p ∧ chosen f q ∧
      ∀ v ∈ N.graph.vertices, v ≠ N.graph.root →
        (f v).2.2 = v ∧ (f v).2.1 ∈ N.graph.weights (f v).1 v := by
  let S := fun e => e ∈ p ∨ e ∈ q
  have uniq : ∀ e, S e → ∀ d, S d → e.2.2 = d.2.2 → e = d := by
    rintro e (a|a) d (b|b) eq
    · exact selfCompat N.acyclic hp e a d b eq
    · exact h e a d b eq
    · exact symCompat h e a d b eq
    exact selfCompat N.acyclic hq e a d b eq
  have pick (v : Vert n) : ∃ d : Step n, (∀ e, S e → e.2.2 = v → d = e) ∧
      (v ∈ N.graph.vertices → v ≠ N.graph.root →
        d.2.2 = v ∧ d.2.1 ∈ N.graph.weights d.1 v) := by
    by_cases ex : ∃ e, S e ∧ e.2.2 = v
    · obtain ⟨d,hd,rfl⟩ := ex
      refine ⟨d, fun e he eq => uniq _ hd _ he eq.symm, fun _ _ => ⟨rfl,?_⟩⟩
      exact hd.elim (fun a => edgeValid hp a) (fun a => edgeValid hq a)
    have vac (d : Step n) : ∀ e, S e → e.2.2 = v → d = e :=
      fun e he eq => (ex ⟨e,he,eq⟩).elim
    by_cases b : v ∈ N.graph.vertices ∧ v ≠ N.graph.root
    · obtain ⟨d,hd⟩ := parent N b.1 b.2
      exact ⟨d,vac _,fun _ _ => hd⟩
    exact ⟨(v,0,v),vac _,fun a c => (b ⟨a,c⟩).elim⟩
  choose f hf hg using pick
  exact ⟨f,fun e he => hf _ _ (.inl he) rfl, fun e he => hf _ _ (.inr he) rfl,hg⟩

lemma pickedPath (N : Network n m) (f : Vert n → Step n)
    (h : ∀ v ∈ N.graph.vertices, v ≠ N.graph.root →
      (f v).2.2 = v ∧ (f v).2.1 ∈ N.graph.weights (f v).1 v)
    (v : Vert n) (hv : v ∈ N.graph.vertices) :
    ∃ p, follows N.graph N.graph.root v p ∧ chosen f p := by
  by_cases e : v = N.graph.root
  · exact ⟨[],nilPath.mpr e.symm,by simp [chosen]⟩
  obtain ⟨a,b⟩ := h v hv e
  have arc' : arc N.graph (f v).1 v := ⟨_,b⟩
  have dec := Br.descendants_card_lt N arc'
  have upper : (Br.descendants N.graph (f v).1).card ≤ n := by
    simpa [Vert] using Finset.card_le_univ (Br.descendants N.graph (f v).1)
  obtain ⟨p,hp,hc⟩ := pickedPath N f h _ (N.arcEndpoints _ _ arc').1
  refine ⟨p ++ [f v], appendPath hp ?_, ?_⟩
  · generalize he : f v = d at a b ⊢
    obtain ⟨i,l,j⟩ := d
    change j = v at a
    exact consPath.mpr ⟨rfl,by simpa [a] using b,nilPath.mpr a⟩
  intro d hd
  rcases List.mem_append.mp hd with g|g
  · exact hc d g
  rw [List.mem_singleton.mp g, a]
termination_by n - (Br.descendants N.graph v).card
decreasing_by omega

lemma choicesCompat {f : Vert n → Step n} (a : chosen f p) (b : chosen f q) :
    compatible p q := by
  intro i hi j hj e
  exact (a _ hi).symm.trans ((congrArg f e).trans (b _ hj))

lemma extend {i j : Fin m} (hp : follows N.graph N.graph.root (N.labels i) p)
    (hq : follows N.graph N.graph.root (N.labels j) q) (h : compatible p q) :
    ∃ a : Fin m → WeightedPath n, (∀ x, follows N.graph N.graph.root (N.labels x) (a x)) ∧
      (∀ x y, compatible (a x) (a y)) ∧ a i = p ∧ a j = q := by
  obtain ⟨f,fp,fq,hf⟩ := selection hp hq h
  choose a ha ca using fun x => pickedPath N f hf (N.labels x) (leaf N x).1
  exact ⟨a,ha,fun i j => choicesCompat (ca i) (ca j),
    sameEnd N.acyclic (ha i) hp (choicesCompat (ca i) fp),
    sameEnd N.acyclic (ha j) hq (choicesCompat (ca j) fq)⟩

end NelpPairs.Trace
