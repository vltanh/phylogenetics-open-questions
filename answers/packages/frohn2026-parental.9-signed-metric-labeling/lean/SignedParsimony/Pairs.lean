module

public import SignedParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def pairs (U : Finset ℕ) := (U ×ˢ U).filter fun e => e.1 < e.2

@[simp] lemma pair_mem {U : Finset ℕ} {e : Arc} :
    e ∈ pairs U ↔ (e.1 ∈ U ∧ e.2 ∈ U) ∧ e.1 < e.2 := by simp [pairs]

@[simp] lemma edge_mem {E : Energy} {e : Arc} :
    e ∈ E.edges ↔ e ∈ pairs E.vertices ∧ E.weight e ≠ 0 := by
  simp [Energy.edges,and_assoc]

def ordered (u v : ℕ) : Arc := if u < v then (u,v) else (v,u)

lemma ordered_left {u v : ℕ} (h : u < v) : ordered u v = (u,v) := ite_eq_left h

lemma ordered_swap (u v : ℕ) : ordered u v = ordered v u := by
  unfold ordered
  split_ifs <;> grind

lemma ordered_mem {u v : ℕ} {U : Finset ℕ} (hu : u ∈ U) (hv : v ∈ U) (ne : u ≠ v) :
    ordered u v ∈ pairs U := by
  rcases ne.lt_or_gt with p|p
  · rw [ordered_left p]
    exact pair_mem.mpr ⟨⟨hu,hv⟩,p⟩
  rw [ordered_swap,ordered_left p]
  exact pair_mem.mpr ⟨⟨hv,hu⟩,p⟩

lemma ordered_set (u v : ℕ) :
    ({(ordered u v).1,(ordered u v).2} : Finset ℕ) = {u,v} := by
  unfold ordered
  split
  · exact rfl
  exact pair_comm v u

lemma ordered_of_set {a b u v : ℕ} (ne : u ≠ v) (lt : a < b)
    (he : ({a,b} : Finset ℕ) = {u,v}) : ordered u v = (a,b) := by
  have hx : u ∈ ({a,b} : Finset ℕ) := by rw [he]; simp
  have hy : v ∈ ({a,b} : Finset ℕ) := by rw [he]; simp
  simp only [mem_insert,mem_singleton] at hx hy
  unfold ordered
  grind

lemma ordered_iff {a b u v : ℕ} (ne : u ≠ v) (lt : a < b) :
    ({u,v} : Finset ℕ) = {a,b} ↔ (a,b) = ordered u v := by
  refine ⟨fun h => (ordered_of_set ne lt h.symm).symm,?_⟩
  intro h
  simpa [← h] using (ordered_set u v).symm

def delta (x : Assignment) (e : Arc) : ℤ := if x e.1 = x e.2 then 0 else 1

lemma ordered_delta (x : Assignment) (u v : ℕ) : delta x (ordered u v) = delta x (u,v) := by
  simp [ordered,delta]
  split <;> simp [eq_comm]

lemma delta_mul (x : Assignment) (e : Arc) (c : ℤ) :
    c * delta x e = if x e.1 = x e.2 then 0 else c := by rw [delta]; split <;> simp

lemma eval_edges (E : Energy) (x : Assignment) : E.eval x =
    E.offset + (∑ v ∈ E.vertices, E.unary v (x v)) +
      ∑ e ∈ E.edges, E.weight e * delta x e := by
  simp_rw [Energy.eval,delta_mul]

lemma eval_pairs (E : Energy) (x : Assignment) : E.eval x =
    E.offset + (∑ v ∈ E.vertices, E.unary v (x v)) +
      ∑ e ∈ pairs E.vertices, E.weight e * delta x e := by
  rw [eval_edges]
  congr 1
  refine sum_subset (fun _ h => (edge_mem.mp h).1) ?_
  intro e h n
  have z := not_not.mp fun p => n (edge_mem.mpr ⟨h,p⟩)
  rw [z,zero_mul]

end SignedParsimony
