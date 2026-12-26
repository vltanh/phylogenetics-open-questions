module

public import LevelOneTriples.KLevelDefs

set_option autoImplicit false

@[expose] public section

open LevelOneTriples Finset

namespace LevelOneTriplesChallenge

theorem level_one_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, SemiBinary G (levelOneInstance n clauses).taxa ∧ LevelOne G ∧
        Agrees G (levelOneInstance n clauses) := by
  sorry

theorem normal_one_reticulation_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, Binary G (levelOneInstance n clauses).taxa ∧ Normal G ∧ OneReticulation G ∧
        Agrees G (levelOneInstance n clauses) := by
  sorry

theorem bounded_tree_reduction_correct (degree n : Nat) (clauses : List Clause)
    (hd : 2 ≤ degree) (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, DegreeBoundedTree G (treeInstance degree n clauses).taxa degree ∧
        Agrees G (treeInstance degree n clauses) := by
  sorry

theorem encode_equivalence (n : ℕ) (clauses : List Clause) (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ m, Encodes (constraints n clauses) m := by
  sorry

theorem ordered_forbiddens (G : Network) (n : ℕ) (clauses : List Clause) (h : Valid n clauses)
    (m : ℕ → Bool → Bool) (hm : Encodes (constraints n clauses) m)
    (hord : Ordered G (others n clauses) (extend m (constraints n clauses))) :
    ∀ q ∈ booleanForbiddens (constraints n clauses), ¬ Displays G q := by
  sorry

theorem decode_forbiddens (G : Network) (n : ℕ) (clauses : List Clause)
    (h : Valid n clauses) (c : Taxon → Bool) (hc : SplitColor G (others n clauses) c)
    (hf : ∀ q ∈ booleanForbiddens (constraints n clauses), ¬ Displays G q) :
    Satisfiable clauses := by
  sorry

theorem cactus_lca (G : Network) (X : Finset Taxon) (h : Rooted G X) (hl : LevelOne G)
    (x y : Vertex) (hx : x ∈ G.vertices) (hy : y ∈ G.vertices) :
    ∃ v, Lca G x y v := by
  sorry

theorem one_reticulation_level_one (G : Network) (X : Finset Taxon)
    (h : SemiBinary G X) (hr : OneReticulation G) : LevelOne G := by
  sorry

theorem anchor_color (G : Network) (X O : Finset Taxon)
    (h : Rooted G X) (hl : LevelOne G)
    (hs : truthLeaves O ⊆ X) (hd : Taxon.bottom ∈ X)
    (ho : ∀ x ∈ O, x ≠ .a ∧ x ≠ .bottom)
    (h₁ : Displays G ⟨.sentinel,.a,.b⟩) (h₂ : Displays G ⟨.a,.bottom,.sentinel⟩)
    (h₃ : ¬ Displays G ⟨.a,.bottom,.b⟩)
    (hsd : ∀ x ∈ O, ¬ Displays G ⟨.a,.bottom,x⟩ ∧ ¬ Displays G ⟨.bottom,x,.a⟩) :
    ∃ c, SplitColor G O c := by
  sorry

theorem network_witness (O : Finset Taxon) (c : Taxon → Bool) (h : Auxiliary O c) :
    ∃ G, Binary G ({Taxon.a, Taxon.b, Taxon.bottom, Taxon.sentinel} ∪ O) ∧ Normal G ∧
      OneReticulation G ∧ (∀ q ∈ anchorRequired, Displays G q) ∧
      (∀ q ∈ anchorForbidden, ¬ Displays G q) ∧
      (∀ x ∈ O, ∀ q ∈ onArms x, ¬ Displays G q) ∧ Ordered G O c := by
  sorry

theorem cactus_reverse (n : ℕ) (clauses : List Clause) (h : Valid n clauses) (G : Network)
    (hg : Rooted G (levelOneInstance n clauses).taxa) (hl : LevelOne G)
    (ha : Agrees G (ReducedInstance n clauses)) : Satisfiable clauses := by
  sorry

theorem reduced_cactus_correct (n : ℕ) (clauses : List Clause) (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Rooted G (ReducedInstance n clauses).taxa ∧
      LevelOne G ∧ Agrees G (ReducedInstance n clauses) := by
  sorry

theorem reduced_normal_correct (n : ℕ) (clauses : List Clause) (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Binary G (ReducedInstance n clauses).taxa ∧
      Normal G ∧ OneReticulation G ∧ Agrees G (ReducedInstance n clauses) := by
  sorry

theorem tree_color (G : Network) (d : ℕ) (hd : 2 ≤ d) (O : Finset Taxon)
    (h : DegreeBoundedTree G (treeAnchors d ∪ O) d)
    (ho : ∀ i ∈ O, ∀ j, i ≠ .dummy j)
    (apart : ∀ i ∈ treeAnchors d, ∀ j ∈ treeAnchors d, ∀ k ∈ treeAnchors d ∪ O,
      ¬ Displays G ⟨i,j,k⟩)
    (exclude : ∀ j < d-2, ∀ i ∈ O, ¬ Displays G ⟨.dummy j,i,.a⟩) :
    ∃ c, SplitColor G O c := by
  sorry

theorem tree_witness (degree : ℕ) (hd : 2 ≤ degree) (O : Finset Taxon)
    (c : Taxon → Bool) (h : Auxiliary O c) :
    ∃ G, DegreeBoundedTree G (treeAnchors degree ∪ O) degree ∧
      (∀ x ∈ treeAnchors degree, ∀ y ∈ treeAnchors degree,
        ∀ z ∈ treeAnchors degree ∪ O, ¬ Displays G ⟨x,y,z⟩) ∧
      (∀ i < degree - 2, ∀ x ∈ O, ¬ Displays G ⟨.dummy i,x,.a⟩) ∧ Ordered G O c := by
  sorry

theorem global_level (G : Network) (X : Finset Taxon) (k : ℕ)
    (h : Rooted G X) (hk : KGlobal G k) : LevelAtMost G k := by
  sorry

theorem forcing_lower (G : Network) (X O : Finset Taxon) (k ℓ : ℕ) (hk : 2 ≤ k)
    (h : Rooted G X) (hl : LevelAtMost G ℓ) (g : KForces G k O) : k ≤ ℓ := by
  sorry

theorem k_color (G : Network) (k : ℕ) (hk : 2 ≤ k) (O : Finset Taxon)
    (h : Rooted G (kTaxa k O)) (hl : LevelAtMost G k) (g : KForces G k O) :
    ∃ c, SplitColor G O c := by
  sorry

theorem k_witness (k : ℕ) (hk : 2 ≤ k) (O : Finset Taxon) (c : Taxon → Bool)
    (h : Auxiliary O c) :
    ∃ G, Binary G (kTaxa k O) ∧ Normal G ∧ KGlobal G k ∧ KForces G k O ∧ Ordered G O c := by
  sorry

theorem fixed_level_reverse (k n : ℕ) (clauses : List Clause) (hk : 2 ≤ k)
    (h : Valid n clauses) (G : Network) (hg : Rooted G (kInstance k n clauses).taxa)
    (hl : LevelAtMost G k) (ha : Agrees G (kInstance k n clauses)) : Satisfiable clauses := by
  sorry

theorem fixed_level_normal (k n : ℕ) (clauses : List Clause) (hk : 2 ≤ k)
    (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Binary G (kInstance k n clauses).taxa ∧ Normal G ∧
      KGlobal G k ∧ LevelAtMost G k ∧ (∀ ℓ, LevelAtMost G ℓ → k ≤ ℓ) ∧
      Agrees G (kInstance k n clauses) := by
  sorry

theorem fixed_level_correct (k n : ℕ) (clauses : List Clause) (hk : 2 ≤ k)
    (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Rooted G (kInstance k n clauses).taxa ∧
      LevelAtMost G k ∧ Agrees G (kInstance k n clauses) := by
  sorry

end LevelOneTriplesChallenge
