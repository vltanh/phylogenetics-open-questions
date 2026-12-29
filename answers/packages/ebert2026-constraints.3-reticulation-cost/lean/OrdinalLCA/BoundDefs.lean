module

public import OrdinalLCA.Defs

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

def Topological {n : ℕ} (E : Edges n) : Prop :=
  ∀ u v, E u v = true → u < v

def TreeChild {n : ℕ} (E : Edges n) : Prop :=
  ∀ u, outdegree E u > 0 → ∃ v, E u v = true ∧ indegree E v = 1

def branchMass {n : ℕ} (E : Edges n) : ℕ := ∑ v, (indegree E v - 1)

def hybrids {n : ℕ} (E : Edges n) : Finset (Fin n) :=
  univ.filter fun v => 2 ≤ indegree E v

def separate {n : ℕ} (E : Edges n) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, Below E u v → u = v

def interior {n : ℕ} (E : Edges n) (s : Finset (Fin n)) (z : Fin n) : Finset (Fin n) :=
  univ.filter fun v => v ∉ s ∧ Below E z v ∧ ∃ u ∈ s, Below E v u

def mergerQuota (cap width : ℕ) : ℕ :=
  (width + cap - 3) / (cap - 1)

def guardQuota (cap width : ℕ) : ℕ :=
  (width - 2) / (cap - 1)

def specified {n h g : ℕ} {width : Fin h → ℕ} (E : Edges n)
    (label : Leaf width g ↪ Fin n) (u : (i : Fin h) → Fin (width i) → Fin n) : Prop :=
  (∀ v, outdegree E v = 0 ↔ ∃ a, label a = v) ∧
  (∀ i j, LCA E (label .focus) (label (.marker i j)) (u i j)) ∧
  (∀ i k (j : Fin (width i)) (l : Fin (width k)), i < k →
    Below E (u k l) (u i j) ∧ u k l ≠ u i j) ∧
  (∀ i (j l : Fin (width i)), j ≠ l → ¬ Below E (label (.marker i j)) (u i l))

def guardPool {n : ℕ} (E : Edges n) (A : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun v =>
    2 ≤ indegree E v ∧ Below E x v ∧
      (∃ u ∈ A, Below E v u ∧ v ≠ u) ∧ ¬ (∀ u ∈ A, Below E v u)

def privateTip {n : ℕ} (E : Edges n) (v t : Fin n) : Prop :=
  outdegree E t = 0 ∧ Below E t v ∧
    ∀ w, Below E t w → Below E v w ∨ (Below E w v ∧ indegree E w = 1)

end OrdinalLCA
