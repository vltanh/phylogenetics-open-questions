import IndelMoments.TreeObservedRecovery
import IndelMoments.TreeTopology

/-!
Composition from the joint law on one actual finite tree to the recovered
hierarchy. The certificate contains only tree presentations, route identities,
ancestral path identities, and parameter restrictions. It contains no moment
identity, covariance identity, or assumed recovered clade equality.

Constructing this structural certificate automatically from an arbitrary
Evolution and its biological (unbracketed) clades remains outside this module.
-/

namespace IndelMoments.Tree

noncomputable section

open IndelMoments.TreeTopology

-- BEGIN OBSERVED TOPOLOGY DEFINITIONS
/-- Embed a route through the hole in a tree context. -/
def liftRoute : (context : TreeContext) → {t : Evolution} →
    TipRoute t → TipRoute (plug context t)
  | .hole, _, route => route
  | .edge θ context, _, route => .edge θ (liftRoute context route)
  | .left context sibling, _, route => .left (liftRoute context route)
  | .right sibling context, _, route => .right (liftRoute context route)

/-- A branching presentation of two specified routes in the same whole tree.
Heterogeneous route equality is needed only because `tree_eq` changes the
dependent route type. All its fields are structural or parameter hypotheses. -/
structure PairPlacement (t : Evolution) (first second : TipRoute t)
    (trunk : List Parameters) where
  context : TreeContext
  leftTree : Evolution
  rightTree : Evolution
  left : TipRoute leftTree
  right : TipRoute rightTree
  tree_eq : plug context (.fork leftTree rightTree) = t
  first_eq : HEq (liftRoute context (TipRoute.left (u := rightTree) left)) first
  second_eq : HEq (liftRoute context (TipRoute.right (t := leftTree) right)) second
  ancestor_path : contextPath context = trunk
  left_positive : PathPositive (tipPath left)
  right_positive : PathPositive (tipPath right)

/-- A raw moment in the joint law on every leaf of the fixed whole tree. -/
def routeMoment {t : Evolution} (first second : TipRoute t) (m : ℕ)
    (f g : List Bool → ℝ) : ℝ :=
  mean (bind (uniformString m) (generate t))
    (fun observed => f (tipValue first observed) * g (tipValue second observed))

def routeRelativeVariance {t : Evolution} (first second : TipRoute t) (m : ℕ) : ℝ :=
  normalizedLengthCovariance
    (routeMoment first second m lengthStat (fun _ => 1))
    (routeMoment first second m (fun _ => 1) lengthStat)
    (routeMoment first second m lengthStat lengthStat)

def treeCovarianceMatrix {α : Type*} [DecidableEq α] {t : Evolution}
    (leaf : α → TipRoute t) (m : ℕ) (a b : α) : ℝ :=
  if a = b then 0 else routeRelativeVariance (leaf a) (leaf b) m

/-- A structural correspondence between a biological clade hierarchy and
the paths/routes of one generated tree. Nested internal clades are separated
by a nonempty path of edges with positive offspring variance. Fork bracketing
does not count as an evolutionary edge. -/
structure TopologyPlacement {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hierarchy α) (t : Evolution) (leaf : α → TipRoute t) where
  nodePath : Finset α → List Parameters
  root_path : nodePath Finset.univ = []
  node_positive : ∀ C ∈ H.clusters, PathPositive (nodePath C)
  pairs : ∀ a b : α, a ≠ b →
    PairPlacement t (leaf a) (leaf b) (nodePath (H.pairAncestor a b)) ⊕
      PairPlacement t (leaf b) (leaf a) (nodePath (H.pairAncestor a b))
  nested_paths : ∀ A ∈ H.clusters, ∀ B ∈ H.clusters,
    2 ≤ A.card → A ⊆ B → A ≠ B →
    ∃ extension : List Parameters,
      nodePath A = nodePath B ++ extension ∧ PathPositive extension ∧
      (∀ θ ∈ extension, 0 < offspringVariance θ) ∧ extension ≠ []

def placedHeight {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (m : ℕ) (C : Finset α) : ℝ :=
  nodeVariance (placement.nodePath C) m / nodeMean (placement.nodePath C) m ^ 2
-- END OBSERVED TOPOLOGY DEFINITIONS

theorem tipValue_liftRoute (context : TreeContext) {t : Evolution}
    (route : TipRoute t) (observed : Observation (plug context t)) :
    tipValue (liftRoute context route) observed =
      tipValue route (focusValue context observed) := by
  revert observed
  induction context with
  | hole => intro observed; rfl
  | edge θ context ih => intro observed; exact ih observed
  | left context sibling ih => intro observed; exact ih observed.1
  | right sibling context ih => intro observed; exact ih observed.2

/-- Structural placement converts a pair marginal of one common generated
tree to its actual channel fork, before any chosen moment is evaluated. -/
theorem placed_pair_moment {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (f g : List Bool → ℝ) :
    routeMoment first second m f g =
      forkMoment trunk (tipPath placement.left) (tipPath placement.right) m f g := by
  rcases placement with ⟨context, leftTree, rightTree, left, right,
    tree_eq, first_eq, second_eq, ancestor_path, left_positive, right_positive⟩
  cases tree_eq
  have hfirst : liftRoute context (TipRoute.left (u := rightTree) left) = first :=
    eq_of_heq first_eq
  have hsecond : liftRoute context (TipRoute.right (t := leftTree) right) = second :=
    eq_of_heq second_eq
  unfold routeMoment
  rw [← hfirst, ← hsecond]
  simpa only [tipValue_liftRoute, tipValue, ancestor_path] using
    tree_observed_fork_moment context left right ht m f g

theorem placed_relative_variance {t : Evolution} {first second : TipRoute t}
    {trunk : List Parameters} (placement : PairPlacement t first second trunk)
    (ht : t.Valid) (m : ℕ) (hm : 0 < m) (hp : PathPositive trunk) :
    routeRelativeVariance first second m = nodeVariance trunk m / nodeMean trunk m ^ 2 := by
  unfold routeRelativeVariance
  rw [placed_pair_moment placement ht, placed_pair_moment placement ht,
    placed_pair_moment placement ht]
  exact fork_relative_variance_recovered trunk (tipPath placement.left)
    (tipPath placement.right) m hm hp placement.left_positive placement.right_positive

theorem routeMoment_swap {t : Evolution} (first second : TipRoute t)
    (m : ℕ) (f g : List Bool → ℝ) :
    routeMoment first second m f g = routeMoment second first m g f := by
  unfold routeMoment
  apply mean_congr
  intro observed
  exact mul_comm _ _

theorem routeRelativeVariance_symmetric {t : Evolution}
    (first second : TipRoute t) (m : ℕ) :
    routeRelativeVariance first second m = routeRelativeVariance second first m := by
  unfold routeRelativeVariance normalizedLengthCovariance
  rw [routeMoment_swap first second m lengthStat (fun _ => 1),
    routeMoment_swap first second m (fun _ => 1) lengthStat,
    routeMoment_swap first second m lengthStat lengthStat]
  congr 1 <;> ring

theorem placed_heights_strict {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (m : ℕ) (hm : 0 < m) :
    H.InternalHeights (placedHeight placement m) := by
  intro A hA B hB hcard hsub hne
  obtain ⟨extension, hpath, hpos, hvariance, hnonempty⟩ :=
    placement.nested_paths A hA B hB hcard hsub hne
  unfold placedHeight
  rw [hpath]
  exact node_relative_variance_strict_extension (placement.nodePath B) extension m
    hm (placement.node_positive B hB) hpos hvariance hnonempty

/-- The cophenetic identity is derived from literal joint observations and
the structural certificate; it is not a certificate field. -/
theorem observed_covariance_is_cophenetic {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    treeCovarianceMatrix leaf m = H.cophenetic (placedHeight placement m) := by
  funext a b
  by_cases hab : a = b
  · simp [treeCovarianceMatrix, Hierarchy.cophenetic, hab]
  · simp only [treeCovarianceMatrix, Hierarchy.cophenetic, if_neg hab]
    cases placement.pairs a b hab with
    | inl direct =>
        exact placed_relative_variance direct ht m hm
          (placement.node_positive _ (H.pairAncestor_mem a b))
    | inr reverse =>
        rw [routeRelativeVariance_symmetric]
        exact placed_relative_variance reverse ht m hm
          (placement.node_positive _ (H.pairAncestor_mem a b))

/-- Final topology composition theorem for arbitrarily many leaves: the
algorithm reads only raw moments from one common generated leaf-string law.
Its structural certificate is not an input to `recoverHierarchy`. -/
theorem recoverHierarchy_from_actual_tree {α : Type*} [Fintype α] [DecidableEq α]
    {H : Hierarchy α} {t : Evolution} {leaf : α → TipRoute t}
    (placement : TopologyPlacement H t leaf) (ht : t.Valid) (m : ℕ) (hm : 0 < m) :
    recoverHierarchy (treeCovarianceMatrix leaf m) = H.clusters := by
  rw [observed_covariance_is_cophenetic placement ht m hm]
  exact recoverHierarchy_exact H (placed_heights_strict placement m hm)

end

end IndelMoments.Tree
