module

public import NearStack.RecDefs
public import NearStack.EmbeddingDefs
public import NearStack.RestrictionDefs

set_option autoImplicit false

@[expose] public section

namespace NearStackChallenge
open NearStack Relation

theorem embedding_iff (N : Network) (hN : N.Normal) (a b c : ℤ) :
    N.Embeds a b c ↔ N.HasTriple a b c := by
  sorry

theorem weak_disjoint (N : Network) (a b : ℤ) (W V : Finset ℤ)
    (hw : WeakCandidate N a b W) (hv : WeakCandidate N a b V) : W = V ∨ Disjoint W V := by
  sorry

theorem weak_candidate_unique (N : Network) (hN : N.Normal) (a b g : ℤ)
    (h : N.OtherParent a b g) (W : Finset ℤ) :
    WeakCandidate N a b W ↔ W = N.visible g := by
  sorry

theorem cherry_iff (N : Network) (hN : N.Normal) (a b : ℤ)
    (hl : a ∈ N.leaves) (hr : b ∈ N.leaves) (hne : a ≠ b) :
    N.Cherry a b ↔ (∀ x, ¬ N.HasTriple a x b) ∧ (∀ x, ¬ N.HasTriple b x a) := by
  sorry

theorem ordinary_reduction (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b : ℤ) (h : N.Cherry a b) (hb : 2 < N.leaves.card) :
    ∃ p K, rel N.arcs p a ∧ rel N.arcs p b ∧ N.Reduces K {p,b} b := by
  sorry

theorem retic_reduction (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b g : ℤ) (h : N.OtherParent a b g) :
    ∃ p r c K, rel N.arcs p a ∧ rel N.arcs p r ∧ rel N.arcs g r ∧ rel N.arcs r b ∧
      rel N.arcs g c ∧ N.Reduces K {p,g,r,b} b ∧ K.visible c = N.visible g ∧
      K.inDegree c = 1 ∧ ¬ K.ReticChild c := by
  sorry

theorem eligible_head_order (N : Network) (hN : N.Normal) (v w : ℤ)
    (hv : N.inDegree v = 1) (hvchild : ¬ N.ReticChild v)
    (hvisible : N.visible v ⊆ N.visible w) :
    ∀ A, N.Switching A → ReflTransGen (rel A) w v := by
  sorry

theorem eligible_head_unique (N : Network) (hN : N.Normal) (v w : ℤ)
    (hv : N.inDegree v = 1) (hw : N.inDegree w = 1)
    (hvchild : ¬ N.ReticChild v) (hwchild : ¬ N.ReticChild w)
    (hvisible : N.visible v = N.visible w) (hnonempty : (N.visible v).Nonempty) :
    v = w := by
  sorry

theorem unique_attachment (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b g : ℤ) (h : N.OtherParent a b g) :
    ∃ p r K, rel N.arcs p a ∧ rel N.arcs p r ∧ rel N.arcs g r ∧ rel N.arcs r b ∧
      N.Reduces K {p,g,r,b} b ∧
      ∃! c, K.visible c = N.visible g ∧ K.inDegree c = 1 ∧ ¬ K.ReticChild c := by
  sorry

theorem minimal_collision_has_no_shared_cherry (N M : Network) (h : Collision N M)
    (least : ∀ D E : Network, Collision D E → N.leaves.card ≤ D.leaves.card) :
    (∀ a b, ¬ N.Cherry a b ∧ ¬ M.Cherry a b) ∧
      (∀ a b, ¬ (N.ReticCherry a b ∧ M.ReticCherry a b)) := by
  sorry

theorem quartet_rigidity (N : Network) (hN : N.Normal) (a c y u : ℤ)
    (h : NearStackProof.Recognition.Four N a c y u)
    (h₁ : NearStackProof.Recognition.Pair N a y u)
    (h₂ : NearStackProof.Recognition.Pair N a u y) : False := by
  sorry

theorem representative_test (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b : ℤ) (W : Finset ℤ) (c : ℤ) :
    NearStackProof.Recognition.Test N a b W c ↔
      ∃ g, N.OtherParent a b g ∧ W = N.visible g ∧ c ∈ W := by
  sorry

theorem candidate_visibility (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b g : ℤ) (h : N.OtherParent a b g) :
    NearStackProof.Recognition.candidates N a b = N.visible g := by
  sorry

theorem recognition (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings) (a b : ℤ) :
    N.ReticCherry a b ↔ NearStackProof.Recognition.Accepts N a b := by
  sorry

theorem reconstruction (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (hn : N.NoNearSiblings) (hm : M.NoNearSiblings)
    (he : N.leaves = M.leaves) (hr : SameTriples N M) : N.Isomorphic M := by
  sorry

theorem iso_triples (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (iso : N.Isomorphic M) : SameTriples N M := by
  sorry

theorem conjecture_one_four (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (hn : N.NoNearSiblings) (hm : M.NoNearSiblings) (he : N.leaves = M.leaves) :
    SameTriples N M ↔ N.Isomorphic M := by
  sorry

theorem embedded_reconstruction (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (hn : N.NoNearSiblings) (hm : M.NoNearSiblings) (he : N.leaves = M.leaves) :
    SameEmbeddings N M ↔ N.Isomorphic M := by
  sorry

theorem no_small_collision (N M : Network) (hsize : N.leaves.card ≤ 10) :
    ¬ Collision N M := by
  sorry

theorem table_terminal (N : Network) (hN : N.Normal) (x y z : ℤ) (hz : z ∈ N.nodes) :
    ¬ NearStackProof.Recognition.Pair N x y x ∧ ¬ NearStackProof.Recognition.Pair N x y y ∧
    (NearStackProof.Recognition.Pair N x x z ↔
      N.root ≠ x ∧ z ≠ x ∧ ReflTransGen
        (rel (N.arcs.filter fun e => e.1 ≠ x ∧ e.2 ≠ x)) N.root z) := by
  sorry

theorem table_paired (N : Network) (hN : N.Normal) (rank : ℤ → ℕ)
    (inc : ∀ i j, rel N.arcs i j → rank i < rank j) (x y z : ℤ)
    (hy : rank y < rank x) (hz : rank z < rank x) :
    NearStackProof.Recognition.Pair N x y z ↔
      ∃ p, rel N.arcs p x ∧ NearStackProof.Recognition.Pair N p y z := by
  sorry

theorem table_outgroup (N : Network) (hN : N.Normal) (rank : ℤ → ℕ)
    (inc : ∀ i j, rel N.arcs i j → rank i < rank j) (x y z : ℤ)
    (hx : rank x < rank z) (hy : rank y < rank z) (hn : z ∈ N.nodes) (nz : z ≠ N.root) :
    NearStackProof.Recognition.Pair N x y z ↔
      ∃ p, rel N.arcs p z ∧ NearStackProof.Recognition.Pair N x y p := by
  sorry

theorem witness_five_false_positive :
    witnessFive.Normal ∧ witnessFive.NoNearSiblings ∧ witnessFive.leaves.card = 5 ∧
      FullCandidate witnessFive 1 2 {4} ∧
      (∀ x ∈ witnessFive.leaves \ {1, 2}, witnessFive.HasTriple 1 2 x) ∧
      ¬ witnessFive.ReticCherry 1 2 := by
  sorry

theorem witness_seven_misses_cherries :
    witnessSeven.Normal ∧ witnessSeven.NoNearSiblings ∧ witnessSeven.leaves.card = 7 ∧
      (∀ a b, ¬ witnessSeven.Cherry a b) ∧
      (∀ a b, witnessSeven.ReticCherry a b ↔ (a = 4 ∨ a = 5) ∧ b = 6) ∧
      (∀ a b, witnessSeven.ReticCherry a b → ∀ W, ¬ FullCandidate witnessSeven a b W) := by
  sorry

theorem witness_seven_rules (a c g : ℤ)
    (h : (a = 4 ∧ c = 5 ∧ g = -10) ∨ (a = 5 ∧ c = 4 ∧ g = -11)) :
    witnessSeven.OtherParent a 6 g ∧ witnessSeven.visible g = {c} ∧
    WeakCandidate witnessSeven a 6 {c} ∧
    (∀ x ∈ ({0,1,2,3} : Finset ℤ), witnessSeven.HasTriple c x a ↔ witnessSeven.HasTriple 6 x a) ∧
    (∀ x ∈ ({0,1,2,3} : Finset ℤ), ∀ y ∈ ({0,1,2,3} : Finset ℤ), x ≠ y →
      witnessSeven.HasTriple 6 x y → ¬ witnessSeven.HasTriple a x y → witnessSeven.HasTriple c x y) ∧
    (∀ x ∈ ({0,1,2,3} : Finset ℤ), witnessSeven.HasTriple a c x) ∧ witnessSeven.HasTriple a 0 6 := by
  sorry

end NearStackChallenge
