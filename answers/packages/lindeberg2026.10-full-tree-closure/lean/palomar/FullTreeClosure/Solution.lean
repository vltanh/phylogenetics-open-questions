module

public import FullTreeClosure.RootedTree
public import FullTreeClosure.Pair
public import FullTreeClosure.Gap

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft
open Finset FullTreeClosureDraft.Circuit FullTreeClosureDraft.Cubic

section
variable {X V : Type*}

theorem least_iff_unique (G : Diagram X V) (p : Label X) (v : V) :
    G.Least p v ↔ G.Minimal p v ∧ ∀ w, G.Minimal p w → w = v := by
  exact Proof.least_iff_unique G p v

end

section
variable {X : Type*} [DecidableEq X] [Fintype X]

theorem profile_network [Nonempty X] (P : Profile X) : NetworkOrder P.rel := by
  exact Proof.profile_network P

theorem profile_shallow [Nonempty X] (P : Profile X) (h : Layered P) :
    ShallowOrder P.rel := by
  exact Proof.profile_shallow P h

theorem network_recognition [Nonempty X] (F : OrderOf X) :
    NetworkOrder F ↔ Coherent F := by
  exact Proof.network_recognition F

end

section
variable {X : Type*} [DecidableEq X] [Fintype X] [Nonempty X]

theorem classical_iff_plus (A : Finset (Comparison X)) (h : Realizable A)
    (p q : Label X) : ClassicalClosure A p q ↔ Plus A p q := by
  exact Proof.classical_iff_plus A h p q

theorem represents_iff (F : OrderOf X) (A : Finset (Comparison X)) (hf : NetworkOrder F) :
    Represents F A ↔ Generates F A := by
  exact Proof.represents_iff F A hf

end

section
variable {X : Type*} [DecidableEq X]

theorem masks_iff (P : Profile X) (A : Finset (Comparison X)) (hr : Restricted P.rel A) :
    Same P.rel A ↔ (∀ p, P.used p → Supported A p) ∧ FullMasks P A := by
  exact Proof.masks_iff P A hr

theorem column_bound (P : Profile X) (A : Finset (Comparison X)) (q : Label X)
    (D : Finset X) (h : Same P.rel A) (hq : P.used q) (sub : q.val ⊆ D)
    (incoming : ∀ p, Raw A p q → p.val ⊆ D)
    (close : ∀ p, P.used p → p ≠ q → p.val ⊆ D → P.span p ⊆ D) :
    P.span q ⊆ D := by
  exact Proof.column_bound P A q D h hq sub incoming close

end

section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem wide_label_requires_nontrivial_incoming
    (h : Hierarchy X) (arcs : Finset (Comparison X)) (q : Label X)
    (hc : SameClosure h.clusters arcs) (hq : q.val.card = 2)
    (hwide : q.val ∉ h.clusters) :
    ∃ p, p ≠ q ∧ Raw arcs p q := by
  exact Proof.wide_label_requires_nontrivial_incoming h arcs q hc hq hwide

theorem closure_from_full_masks
    (h : Hierarchy X) (arcs : Finset (Comparison X))
    (hr : ∀ p q, Raw arcs p q → Full h.clusters p q)
    (hs : ∀ p, Supported arcs p)
    (hm : ∀ q c, LeastCluster h.clusters q c →
      ∀ x ∈ c, Seen (Plus arcs) x q) :
    SameClosure h.clusters arcs := by
  exact Proof.closure_from_full_masks h arcs hr hs hm

end

section
variable {N : Type*} [DecidableEq N] [Fintype N]

theorem forced_comparisons (D : Circuit N) (A : Finset (Comparison (Leaf N)))
    (h : Same D.order A) : D.mandatory ⊆ A ∧ D.mandatory.card = 2 * Fintype.card N := by
  exact Proof.forced_comparisons D A h

theorem decode_circuit (D : Circuit N) (A : Finset (Comparison (Leaf N)))
    (h : Same D.order A) :
    D.Hits (selected A) ∧ 2 * Fintype.card N + (selected A).card ≤ A.card := by
  exact Proof.decode_circuit D A h

theorem encode_circuit [Nonempty N] (D : Circuit N) (S : Finset N) (h : D.Hits S) :
    Generates D.order (D.arcs S) ∧ (D.arcs S).card = 2 * Fintype.card N + S.card := by
  exact Proof.encode_circuit D S h

theorem circuit_shallow (D : Circuit N) : ShallowOrder D.order := by
  exact Proof.circuit_shallow D

end

section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem circuit_antisymm (D : Circuit V) (p q : Label (Leaf V)) (k : D.order p q)
    (t : D.order q p) : p = q := by
  exact Proof.circuit_antisymm D p q k t

theorem circuit_disjoint (D : Circuit V) (p q : Label (Leaf V))
    (k : D.order p p) (t : D.order q q) (hp : p.val.card = 2)
    (hq : q.val.card = 2) (ne : p ≠ q) : Disjoint p.val q.val := by
  exact Proof.circuit_disjoint D p q k t hp hq ne

theorem cover_lower (G : Cubic V) (A : Finset (Comparison (Circuit.Leaf (V × Bool))))
    (h : Same G.order A) :
    G.Cover (decode A) ∧ 4 * Fintype.card V + (decode A).card ≤ A.card := by
  exact Proof.cover_lower G A h

theorem cover_upper [Nonempty V] (G : Cubic V) (B : Finset V) (h : G.Cover B) :
    Generates G.order (G.encode B) ∧ (G.encode B).card = 4 * Fintype.card V + B.card := by
  exact Proof.cover_upper G B h

theorem cubic_reduction [Nonempty V] (G : Cubic V) (k : ℕ) :
    (∃ B, G.Cover B ∧ B.card ≤ k) ↔
    ∃ A, Generates G.order A ∧ A.card ≤ 4 * Fintype.card V + k := by
  exact Proof.cubic_reduction G k

end

theorem full_cubic {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : Cubic V) (k : ℕ) :
    ShallowOrder G.order ∧ ((∃ B, G.Cover B ∧ B.card ≤ k) ↔
    ∃ A, Represents G.order A ∧ A.card ≤ 4 * Fintype.card V + k) := by
  exact Proof.full_cubic G k

section
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem cover_gap [Nonempty V] (G : Cubic V) (B : Finset V) (h : G.Cover B)
    (m : ∀ C, G.Cover C → B.card ≤ C.card) :
    Minimum G.order (4 * Fintype.card V + B.card) ∧
    4 * Fintype.card V + B.card ≤ 9 * B.card ∧
    ∀ A, Represents G.order A → G.Cover (decode A) ∧
      (decode A).card - B.card ≤ A.card - (4 * Fintype.card V + B.card) := by
  exact Proof.cover_gap G B h m

theorem circuit_approx [Nonempty V] (D : Circuit V) :
    ∃ S : Finset V, D.Hits S ∧ 3 * S.card ≤ 2 * Fintype.card V ∧
      Represents D.order (D.arcs S) ∧
      ∀ A, Represents D.order A → 3 * (D.arcs S).card ≤ 4 * A.card := by
  exact Proof.circuit_approx D

theorem cubic_approx [Nonempty V] (G : Cubic V) :
    ∃ B : Finset V, G.Cover B ∧ 4 * B.card ≤ 3 * Fintype.card V ∧
      Represents G.order (G.encode B) ∧
      ∀ A, Represents G.order A → 18 * (G.encode B).card ≤ 19 * A.card := by
  exact Proof.cubic_approx G

end

section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem full_tree_generator_lower_bound
    (h : Hierarchy X) (arcs : Finset (Comparison X))
    (hc : SameClosure h.clusters arcs) :
    Budget h ≤ arcs.card := by
  exact Proof.full_tree_generator_lower_bound h arcs hc

theorem full_tree_generator_exists
    (h : Hierarchy X) :
    ∃ arcs : Finset (Comparison X),
      Realizes h.clusters arcs ∧ SameClosure h.clusters arcs ∧ arcs.card = Budget h := by
  exact Proof.full_tree_generator_exists h

theorem tree_minimum (h : Hierarchy X) : Minimum (Full h.clusters) (Budget h) := by
  exact Proof.tree_minimum h

end

section
variable {X : Type*} [Fintype X] [DecidableEq X] {V : Type*}

theorem rooted_tree_minimum (G : Diagram X V) (h : G.Tree) :
    Minimum G.full (if Fintype.card X = 2 then 1 else
      (Fintype.card X).choose 2 - (G.clusters.filter fun c => c.card = 2).card) := by
  exact Proof.rooted_tree_minimum G h

end

section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem pair_cluster_generator_lower_bound
    (rootPair : Label X) (hn : 3 ≤ Fintype.card X) (hp : rootPair.val.card = 2)
    (arcs : Finset (Comparison X))
    (hc : SameClosure (PairClusters rootPair) arcs) :
    (Fintype.card X).choose 2 - 1 ≤ arcs.card := by
  exact Proof.pair_cluster_generator_lower_bound rootPair hn hp arcs hc

theorem pair_cluster_generator_exists
    (rootPair : Label X) (hn : 3 ≤ Fintype.card X) (hp : rootPair.val.card = 2) :
    ∃ arcs : Finset (Comparison X),
      Realizes (PairClusters rootPair) arcs ∧ SameClosure (PairClusters rootPair) arcs ∧
        arcs.card = (Fintype.card X).choose 2 - 1 := by
  exact Proof.pair_cluster_generator_exists rootPair hn hp

theorem pair_minimum (rootPair : Label X) (hn : 3 ≤ Fintype.card X)
    (hp : rootPair.val.card = 2) :
    NetworkOrder (Full (PairClusters rootPair)) ∧
    Minimum (Full (PairClusters rootPair)) ((Fintype.card X).choose 2 - 1) := by
  exact Proof.pair_minimum rootPair hn hp

end

end FullTreeClosureDraft
