module

public import Mathlib

public section

namespace SideProfiles

abbrev Profile := ℕ × ℕ × ℕ

def forbidden (t : Profile) : Prop :=
  t = (1, 1, 1) ∨ t = (0, 1, 2) ∨ t = (0, 1, 3)

def counts (t : Profile) : Fin 3 → ℕ := ![t.1, t.2.1, t.2.2]

/-- Paths inside a specified vertex set, with zero-length paths allowed. -/
def linked {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) (u v : Fin m) : Prop :=
  ∃ d : ℕ, ∃ p : Fin (d+1) ↪ Fin m,
    p 0 = u ∧ p (Fin.last d) = v ∧ (∀ i, p i ∈ U) ∧
    ∀ i : Fin d, G.Adj (p i.castSucc) (p i.succ)

def connectedOn {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, linked G U u v

def biconnectedOn {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) : Prop :=
  3 ≤ U.ncard ∧ connectedOn G U ∧ ∀ v ∈ U, connectedOn G (U \ {v})

/-- Edges are counted once, by their increasing ordered representation. -/
noncomputable def edgeCount {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) : ℕ :=
  {e : Fin m × Fin m | e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 < e.2 ∧ G.Adj e.1 e.2}.ncard

structure Network (n : ℕ) where
  order : ℕ
  graph : SimpleGraph (Fin order)
  leaf : Fin n ↪ Fin order
  connected : connectedOn graph Set.univ
  labelledDegree : ∀ x, (graph.neighborSet (leaf x)).ncard = 1
  internalDegree : ∀ v, (∀ x, leaf x ≠ v) → (graph.neighborSet v).ncard = 3
  levelTwo : ∀ U, biconnectedOn graph U → edgeCount graph U ≤ U.ncard + 1

def isomorphic {n : ℕ} (N M : Network n) : Prop :=
  ∃ e : Fin N.order ≃ Fin M.order, (∀ i, e (N.leaf i) = M.leaf i) ∧
    ∀ u v, N.graph.Adj u v ↔ M.graph.Adj (e u) (e v)

noncomputable def distance {n : ℕ} (N : Network n) (i j : Fin n) : ℕ :=
  N.graph.dist (N.leaf i) (N.leaf j)

def identifiable {n : ℕ} (N : Network n) : Prop :=
  ∀ M : Network n, (∀ i j, distance N i j = distance M i j) → isomorphic N M

/-- A theta in a level-two graph is an entire rank-two blob. Match each
strand to its ordered path positions; distinct initial edges exclude duplicate
copies of a bare pole edge. U records its vertex support. -/
def theta {n : ℕ} (N : Network n) (U : Set (Fin N.order)) (t : Profile) : Prop :=
  t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    ∃ s v : Fin N.order,
    ∃ p : (j : Fin 3) → (Fin (counts t j + 2) ↪ Fin N.order),
    (∀ j, p j 0 = s ∧ p j (Fin.last (counts t j + 1)) = v ∧
      ∀ i : Fin (counts t j + 1), N.graph.Adj (p j i.castSucc) (p j i.succ)) ∧
    Function.Injective (fun j => p j ⟨1, by omega⟩) ∧
    (∀ i j, i ≠ j → ∀ a b, p i a = p j b → p i a = s ∨ p i a = v) ∧
    ∀ w, w ∈ U ↔ ∃ i j, p i j = w

def allowed {n : ℕ} (N : Network n) (S : Set Profile) : Prop :=
  ∀ U t, theta N U t → t ∈ S

def sufficient (S : Set Profile) : Prop :=
  ∀ n, 2 ≤ n → ∀ N : Network n, allowed N S → identifiable N

def onlyTheta {n : ℕ} (N : Network n) (t : Profile) : Prop :=
  ∃ U, theta N U t ∧ ∀ V p, theta N V p → V = U ∧ p = t

end SideProfiles

namespace SideProfilesChallenge
open SideProfiles

theorem ambiguity_forces_type {n : ℕ} (hn : 2 ≤ n) (N : Network n) (h : ¬ identifiable N) :
    ∃ U t, theta N U t ∧ forbidden t := by
  sorry

theorem sharp_rule (S : Set Profile) :
    sufficient S ↔ ∀ t ∈ S, ¬ forbidden t := by
  sorry

theorem single_blob_witness (t : Profile) (ht : forbidden t) :
    ∃ n, 2 ≤ n ∧ ∃ N : Network n, onlyTheta N t ∧ ¬ identifiable N := by
  sorry

theorem two_ports_suffice {n : ℕ} (hn : 2 ≤ n) (N : Network n)
    (h : ∀ U t, theta N U t → 2 ≤ t.2.1) : identifiable N := by
  sorry

theorem six_taxon_witness :
    ∃ N M : Network 6, onlyTheta N (1, 1, 1) ∧ ¬ isomorphic N M ∧
      (∀ i j, distance N i j = distance M i j) ∧
      ∀ i j, distance N i j = if i = j then 0 else if i.val / 2 = j.val / 2 then 3 else 8 := by
  sorry

end SideProfilesChallenge
