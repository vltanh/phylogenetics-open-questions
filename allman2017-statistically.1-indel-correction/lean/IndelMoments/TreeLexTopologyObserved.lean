import IndelMoments.TreeIndelQuotient
import IndelMoments.TreeTopologyObserved

/-!
The lexicographic pair of actual recovered ancestral moments identifies the
hierarchy obtained by contracting pure-substitution internal edges. All raw
moments below belong to the same original finite generated tree. Structural
certificates specify original pair placements and pure path extensions; they
do not specify a moment identity or an independently generated quotient tree.
-/

namespace IndelMoments.Tree

noncomputable section

open IndelMoments.TreeTopology

-- BEGIN LEX TOPOLOGY DEFINITIONS
def routeAncestorMean {t : Evolution} (first second : TipRoute t) (m : ℕ) : ℝ :=
  ancestralMeanFromMoments
    (routeMoment first second m lengthStat (fun _ => 1))
    (routeMoment first second m (fun _ => 1) lengthStat)
    (routeMoment first second m lengthStat lengthStat)
    (routeMoment first second m signStat signStat)
    (routeMoment first second m pairStat pairStat)

def routeLexLabel {t : Evolution} (first second : TipRoute t) (m : ℕ) : ℝ ×ₗ ℝ :=
  toLex (routeRelativeVariance first second m, routeAncestorMean first second m)

def treeLexMatrix {α : Type*} [DecidableEq α] {t : Evolution}
    (leaf : α → TipRoute t) (m : ℕ) (a b : α) : ℝ ×ₗ ℝ :=
  if a = b then 0 else routeLexLabel (leaf a) (leaf b) m

/-- The original LCA lies below the chosen component representative along a
pure-indel path. Its two descendants retain their original joint law. -/
structure QuotientPairPlacement (t : Evolution) (first second : TipRoute t)
    (representative : List Parameters) where
  pureTail : List Parameters
  tail_positive : PathPositive pureTail
  tail_pure : PurePath pureTail
  original : PairPlacement t first second (representative ++ pureTail)

/-- A structural presentation of the pure-substitution contraction. All
fields concern original paths/routes or valid edge parameters. In particular,
strictly nested internal quotient clades are separated by at least one edge
whose insertion/deletion action is nontrivial. -/
structure LexTopologyPlacement {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) (t : Evolution) (leaf : α → TipRoute t) where
  nodePath : Finset α → List Parameters
  root_path : nodePath Finset.univ = []
  node_positive : ∀ C ∈ H.clusters, PathPositive (nodePath C)
  pairs : ∀ a b : α, a ≠ b →
    QuotientPairPlacement t (leaf a) (leaf b) (nodePath (H.pairAncestor a b)) ⊕
      QuotientPairPlacement t (leaf b) (leaf a) (nodePath (H.pairAncestor a b))
  nested_paths : ∀ A ∈ H.clusters, ∀ B ∈ H.clusters,
    2 ≤ A.card → A ⊆ B → A ≠ B →
    ∃ extension : List Parameters,
      nodePath A = nodePath B ++ extension ∧ PathPositive extension ∧
      ∃ θ ∈ extension, ¬ PureIndel θ

def placedLexHeight {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (m : ℕ) (C : Finset α) : ℝ ×ₗ ℝ :=
  nodeLabel (placement.nodePath C) m
-- END LEX TOPOLOGY DEFINITIONS

theorem placed_ancestor_mean {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive trunk) :
    routeAncestorMean first second m = nodeMean trunk m := by
  unfold routeAncestorMean
  rw [placed_pair_moment placement ht, placed_pair_moment placement ht,
    placed_pair_moment placement ht, placed_pair_moment placement ht,
    placed_pair_moment placement ht]
  exact fork_ancestral_mean_recovered trunk (tipPath placement.left)
    (tipPath placement.right) m hm hp placement.left_positive placement.right_positive

theorem placed_lex_label {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive trunk) :
    routeLexLabel first second m = nodeLabel trunk m := by
  unfold routeLexLabel nodeLabel
  rw [placed_relative_variance placement ht m hm hp,
    placed_ancestor_mean placement ht m hm hp]

theorem routeAncestorMean_symmetric {t : Evolution}
    (first second : TipRoute t) (m : ℕ) :
    routeAncestorMean first second m = routeAncestorMean second first m := by
  change
    (1 + routeRelativeVariance first second m -
      2 * routeMoment first second m pairStat pairStat /
        (routeMoment first second m signStat signStat) ^ 2)⁻¹ =
    (1 + routeRelativeVariance second first m -
      2 * routeMoment second first m pairStat pairStat /
        (routeMoment second first m signStat signStat) ^ 2)⁻¹
  rw [routeRelativeVariance_symmetric first second m,
    routeMoment_swap first second m pairStat pairStat,
    routeMoment_swap first second m signStat signStat]

theorem routeLexLabel_symmetric {t : Evolution}
    (first second : TipRoute t) (m : ℕ) :
    routeLexLabel first second m = routeLexLabel second first m := by
  unfold routeLexLabel
  rw [routeRelativeVariance_symmetric first second m,
    routeAncestorMean_symmetric first second m]

/-- The equality of labels within a contracted component is deduced from
the original stochastic model and the structural pure-tail certificate. -/
theorem quotient_placed_lex_label {t : Evolution} {first second : TipRoute t}
    {representative : List Parameters}
    (placement : QuotientPairPlacement t first second representative)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive representative) :
    routeLexLabel first second m = nodeLabel representative m := by
  rw [placed_lex_label placement.original ht m hm
    (pathPositive_append representative placement.pureTail hp placement.tail_positive)]
  rcases node_pure_extension representative placement.pureTail m placement.tail_pure
    with ⟨hM, hV⟩
  simp only [nodeLabel, hM, hV]

theorem placed_lex_heights_strict {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (m : ℕ) (hm : 0 < m) :
    H.InternalHeights (placedLexHeight placement m) := by
  intro A hA B hB hcard hsub hne
  obtain ⟨extension, hpath, hpositive, hactive⟩ :=
    placement.nested_paths A hA B hB hcard hsub hne
  unfold placedLexHeight
  rw [hpath]
  exact nodeLabel_extension_lt (placement.nodePath B) extension m hm
    (placement.node_positive B hB) hpositive hactive

theorem observed_lex_is_cophenetic {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    treeLexMatrix leaf m = H.cophenetic (placedLexHeight placement m) := by
  funext a b
  by_cases hab : a = b
  · simp [treeLexMatrix, Hierarchy.cophenetic, hab]
  · simp only [treeLexMatrix, Hierarchy.cophenetic, if_neg hab]
    cases placement.pairs a b hab with
    | inl direct =>
        exact quotient_placed_lex_label direct ht m hm
          (placement.node_positive _ (H.pairAncestor_mem a b))
    | inr reverse =>
        rw [routeLexLabel_symmetric]
        exact quotient_placed_lex_label reverse ht m hm
          (placement.node_positive _ (H.pairAncestor_mem a b))

/-- The population algorithm reads only moments of one original generated
tree. Its output is the complete pure-substitution quotient hierarchy; neither
the latent hierarchy nor the certificate is supplied to the algorithm. -/
theorem recover_quotient_from_actual_tree {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    recoverHierarchy (treeLexMatrix leaf m) = H.clusters := by
  rw [observed_lex_is_cophenetic placement ht m hm]
  exact recoverHierarchy_exact H (placed_lex_heights_strict placement m hm)

theorem nodeLabel_root (m : ℕ) : nodeLabel [] m = toLex (0, (m : ℝ)) := by
  unfold nodeLabel nodeVariance nodeMean nodeSecond rootedPath
  simp only [mean_bind, along, mean_point, uniform_mean_length, uniform_mean_length_sq]
  simp

/-- The least off-diagonal lexicographic label gives both the zero root
variance and its unknown fixed length, including the case m = 1. -/
theorem quotient_root_label_is_min {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : LexTopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m)
    (hsize : 2 ≤ Fintype.card α) :
    (∀ a b : α, a ≠ b → toLex (0, (m : ℝ)) ≤ treeLexMatrix leaf m a b) ∧
      ∃ a b : α, a ≠ b ∧ treeLexMatrix leaf m a b = toLex (0, (m : ℝ)) := by
  have h := root_height_is_min H (placed_lex_heights_strict placement m hm) hsize
  have hroot : placedLexHeight placement m Finset.univ = toLex (0, (m : ℝ)) := by
    unfold placedLexHeight
    rw [placement.root_path, nodeLabel_root]
  rw [← observed_lex_is_cophenetic placement ht m hm, hroot] at h
  exact h

end

end IndelMoments.Tree
