import BinaryUltrametricDeletion.Reduction
import BinaryUltrametricDeletion.Network
import BinaryUltrametricDeletion.Bridge

namespace BinaryUltrametricDeletion

/-- Realization by an actual finite rooted equidistant DAG, using its full
sets of simple up-down path weights. This definition does not assume a
strong triangle inequality or a bound on the size of a realizing graph. -/
def HasDAGRealization {α : Type*} (d : α → α → ℕ) (S : Finset α) : Prop :=
  ∃ (V : Type) (inst : Fintype V)
    (N : @WeightedRootedDAG V {x : α // x ∈ S} inst),
    @WeightedRootedDAG.DisplaysSingleton V {x : α // x ∈ S} inst N
      (fun x y => (d x.val y.val : ℝ))

/-- An actual finite full binary tree with strictly positive rational arcs,
whose pair distances are sums along its unique paths. -/
def HasPositiveBinaryTreeRealization {α : Type*} [DecidableEq α]
    (d : α → α → ℕ) (S : Finset α) : Prop :=
  ∃ t : HeightTree α, t.WellFormed ∧ t.leaves = S ∧
    ∀ x ∈ S, ∀ y ∈ S, t.pairPathLength x y = (d x y : ℚ)

/-- A concrete graph witness additionally carries exact binary degrees,
unique parents, positive arc lengths and complete leaf labelling. -/
def HasPositiveBinaryDAGRealization {α : Type*} (d : α → α → ℕ) (S : Finset α) : Prop :=
  ∃ (V : Type) (inst : Fintype V)
    (N : @WeightedRootedDAG V {x : α // x ∈ S} inst),
    @IsPositiveBinaryTreeDAG V {x : α // x ∈ S} inst N ∧
      @WeightedRootedDAG.DisplaysSingleton V {x : α // x ∈ S} inst N
        (fun x y => (d x.val y.val : ℝ))

def DAGDeletionAtMost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  ∃ K : Finset (Label n), K.card ≤ k ∧ HasDAGRealization (reductionDistance G) (retained K)

/-- The graph-to-metric implication is a proved theorem of the concrete
directed-path model, not an assumption inside `HasDAGRealization`. -/
theorem hasDAGRealization_isUltraOn {α : Type*} {d : α → α → ℕ} {S : Finset α}
    (h : HasDAGRealization d S) : IsUltraOn d S := by
  obtain ⟨V, inst, N, hN⟩ := h
  letI : Fintype V := inst
  intro x hx y hy z hz
  have ht := N.singleton_impliesUltra hN ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  have ht' : (d x z : ℝ) ≤ (max (d x y) (d y z) : ℕ) := by
    simpa only [Nat.cast_max] using ht
  exact_mod_cast ht'

/-- The actual full binary tree is converted to an actual finite DAG; the
bridge proves equality of all up-down distance sets in that graph. -/
theorem positiveBinaryTree_hasPositiveDAGRealization {α : Type*} [DecidableEq α]
    {d : α → α → ℕ} {S : Finset α}
    (h : HasPositiveBinaryTreeRealization d S) : HasPositiveBinaryDAGRealization d S := by
  obtain ⟨t, ht, hS, hpair⟩ := h
  subst S
  refine ⟨HeightTree.TreeVertex t, HeightTree.treeVertexFintype t,
    HeightTree.treeDAG t ht, HeightTree.treeDAG_isPositiveBinary t ht, ?_⟩
  have hd := HeightTree.treeDAG_displaysSingleton t ht
  have heq : (fun x y : {x // x ∈ t.leaves} => (t.pairDistance x.val y.val : ℝ)) =
      (fun x y : {x // x ∈ t.leaves} => (d x.val y.val : ℝ)) := by
    funext x y
    have hq := hpair x.val x.property y.val y.property
    rw [HeightTree.pairPathLength_eq t ht x.property y.property] at hq
    have he : t.pairDistance x.val y.val = d x.val y.val := by exact_mod_cast hq
    rw [he]
  rw [heq] at hd
  exact hd

theorem positiveBinaryDAG_hasDAGRealization {α : Type*}
    {d : α → α → ℕ} {S : Finset α}
    (h : HasPositiveBinaryDAGRealization d S) : HasDAGRealization d S := by
  obtain ⟨V, inst, N, _, hd⟩ := h
  exact ⟨V, inst, N, hd⟩

theorem positiveBinaryTree_hasDAGRealization {α : Type*} [DecidableEq α]
    {d : α → α → ℕ} {S : Finset α}
    (h : HasPositiveBinaryTreeRealization d S) : HasDAGRealization d S :=
  positiveBinaryDAG_hasDAGRealization (positiveBinaryTree_hasPositiveDAGRealization h)

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The lower cost map works even for the larger class of all nonnegative
equidistant rooted DAGs, without binary or tree-child restrictions. -/
theorem dag_deletion_gives_cover (K : Finset (Label n))
    (hK : HasDAGRealization (reductionDistance G) (retained K)) :
    IsVertexCover G (deletionCover K) ∧ (deletionCover K).card ≤ K.card := by
  exact ⟨deletionCover_isVertexCover G K (hasDAGRealization_isUltraOn hK),
    card_deletionCover_le K⟩

theorem dagDeletionAtMost_implies_coverAtMost (k : ℕ) :
    DAGDeletionAtMost G k → CoverAtMost G k := by
  rintro ⟨K, hsize, hK⟩
  have hc := dag_deletion_gives_cover G K hK
  exact ⟨deletionCover K, hc.2.trans hsize, hc.1⟩

/-- The upper cost map constructs a positive binary tree and verifies its
actual path sums, not merely an abstract ultrametric inequality. -/
theorem coverDeletions_hasPositiveBinaryTree (hn : 0 < n)
    {C : Finset (Fin n)} (hC : IsVertexCover G C) :
    HasPositiveBinaryTreeRealization (reductionDistance G) (retained (coverDeletions C)) := by
  obtain ⟨t, ht, hleaves, _, hpair⟩ := canonical_tree_witness hn C
  refine ⟨t, ht, hleaves, ?_⟩
  intro x hx y hy
  have hxt : x ∈ t.leaves := by rw [hleaves]; exact hx
  have hyt : y ∈ t.leaves := by rw [hleaves]; exact hy
  rw [hpair x hxt y hyt, reductionDistance_eq_canonical_of_cover G hC hx hy]

theorem coverDeletions_hasPositiveBinaryDAG (hn : 0 < n)
    {C : Finset (Fin n)} (hC : IsVertexCover G C) :
    HasPositiveBinaryDAGRealization (reductionDistance G) (retained (coverDeletions C)) :=
  positiveBinaryTree_hasPositiveDAGRealization (coverDeletions_hasPositiveBinaryTree G hn hC)

/-- The exact budget equivalence holds unconditionally for actual finite
equidistant DAG realizations, with explicit positive binary tree witnesses. -/
theorem dagDeletionAtMost_iff_coverAtMost (hn : 0 < n) (k : ℕ) :
    DAGDeletionAtMost G k ↔ CoverAtMost G k := by
  constructor
  · exact dagDeletionAtMost_implies_coverAtMost G k
  · rintro ⟨C, hsize, hC⟩
    refine ⟨coverDeletions C, ?_, positiveBinaryTree_hasDAGRealization
      (coverDeletions_hasPositiveBinaryTree G hn hC)⟩
    simpa only [card_coverDeletions] using hsize

/-- Both endpoints of the class-inclusion theorem already have the exact
same optimum: actual positive binary trees and all actual equidistant DAGs. -/
theorem positiveBinaryDAG_budget_iff_coverAtMost (hn : 0 < n) (k : ℕ) :
    (∃ K : Finset (Label n), K.card ≤ k ∧
      HasPositiveBinaryDAGRealization (reductionDistance G) (retained K)) ↔
      CoverAtMost G k := by
  constructor
  · rintro ⟨K, hsize, hK⟩
    exact dagDeletionAtMost_implies_coverAtMost G k
      ⟨K, hsize, positiveBinaryDAG_hasDAGRealization hK⟩
  · rintro ⟨C, hsize, hC⟩
    refine ⟨coverDeletions C, ?_, coverDeletions_hasPositiveBinaryDAG G hn hC⟩
    simpa only [card_coverDeletions] using hsize

theorem dagDeletion_minimum_iff_cover_minimum (hn : 0 < n) (t : ℕ) :
    IsLeast {k : ℕ | DAGDeletionAtMost G k} t ↔
      IsLeast {k : ℕ | CoverAtMost G k} t := by
  have hs : {k : ℕ | DAGDeletionAtMost G k} = {k : ℕ | CoverAtMost G k} := by
    ext k
    exact dagDeletionAtMost_iff_coverAtMost G hn k
  rw [hs]

/-- Every feasible network deletion has a no-larger normalized deletion
keeping all anchors, with an explicit positive binary tree witness. -/
theorem normalize_dag_deletion (hn : 0 < n) (K : Finset (Label n))
    (hK : HasDAGRealization (reductionDistance G) (retained K)) :
    (coverDeletions (deletionCover K)).card ≤ K.card ∧
      HasPositiveBinaryTreeRealization (reductionDistance G)
        (retained (coverDeletions (deletionCover K))) ∧
      (∀ i : Fin n, w i ∈ retained (coverDeletions (deletionCover K))) := by
  have hc := dag_deletion_gives_cover G K hK
  refine ⟨?_, coverDeletions_hasPositiveBinaryTree G hn hc.1, ?_⟩
  · simpa only [card_coverDeletions] using hc.2
  · intro i
    simp

/-- Structural class inclusions suffice: every realization is an actual
equidistant DAG, and every positive binary tree with at least two leaves is admitted.
These are model inclusions, not assumptions about an optimum or about a
strong triangle inequality. -/
theorem realization_class_budget_iff (hn : 2 ≤ n)
    (F : (Label n → Label n → ℕ) → Finset (Label n) → Prop)
    (hcontains : ∀ d S, 2 ≤ S.card → HasPositiveBinaryDAGRealization d S → F d S)
    (hcontained : ∀ d S, F d S → HasDAGRealization d S) (k : ℕ) :
    (∃ K : Finset (Label n), K.card ≤ k ∧ F (reductionDistance G) (retained K)) ↔
      CoverAtMost G k := by
  constructor
  · rintro ⟨K, hsize, hK⟩
    apply dagDeletionAtMost_implies_coverAtMost G k
    exact ⟨K, hsize, hcontained _ _ hK⟩
  · rintro ⟨C, hsize, hC⟩
    have hcard : 2 ≤ (retained (coverDeletions C)).card := by
      rw [card_retained_coverDeletions]
      omega
    refine ⟨coverDeletions C, ?_, hcontains _ _ hcard
      (coverDeletions_hasPositiveBinaryDAG G (by omega) hC)⟩
    simpa only [card_coverDeletions] using hsize

theorem realization_class_minimum_iff (hn : 2 ≤ n)
    (F : (Label n → Label n → ℕ) → Finset (Label n) → Prop)
    (hcontains : ∀ d S, 2 ≤ S.card → HasPositiveBinaryDAGRealization d S → F d S)
    (hcontained : ∀ d S, F d S → HasDAGRealization d S) (t : ℕ) :
    IsLeast {k : ℕ | ∃ K : Finset (Label n),
      K.card ≤ k ∧ F (reductionDistance G) (retained K)} t ↔
      IsLeast {k : ℕ | CoverAtMost G k} t := by
  have hs : {k : ℕ | ∃ K : Finset (Label n),
      K.card ≤ k ∧ F (reductionDistance G) (retained K)} =
      {k : ℕ | CoverAtMost G k} := by
    ext k
    exact realization_class_budget_iff G hn F hcontains hcontained k
  rw [hs]

theorem realization_class_full_iff_edgeless (hn : 2 ≤ n)
    (F : (Label n → Label n → ℕ) → Finset (Label n) → Prop)
    (hcontains : ∀ d S, 2 ≤ S.card → HasPositiveBinaryDAGRealization d S → F d S)
    (hcontained : ∀ d S, F d S → HasDAGRealization d S) :
    F (reductionDistance G) Finset.univ ↔ ∀ i j, ¬ G.Adj i j := by
  constructor
  · intro h
    exact (full_ultrametric_iff_edgeless G).mp
      (hasDAGRealization_isUltraOn (hcontained _ _ h))
  · intro h
    have hc : IsVertexCover G ∅ := by
      intro i j he
      exact (h i j he).elim
    have hcard : 2 ≤ (retained (coverDeletions (∅ : Finset (Fin n)))).card := by
      rw [card_retained_coverDeletions]
      omega
    have ht := hcontains _ _ hcard (coverDeletions_hasPositiveBinaryDAG G (by omega) hc)
    simpa only [coverDeletions, Finset.image_empty, retained, Finset.sdiff_empty] using ht

end Graph

end BinaryUltrametricDeletion
