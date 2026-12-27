module

public import SignedParsimony.Main

set_option autoImplicit false

@[expose] public section

namespace SignedParsimonyChallenge

open SignedParsimony

theorem exact_boundary_tables (N : Network) (hN : SemiSimplex N) (S : Finset ℕ)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ S)
    (x : Character) (hx : rootedLabeling N S label x) :
    ∃ V : ℕ → ℕ → ℕ → ℕ, BoundaryTables N S label V ∧
      attainableMinimum (fun A => validLineage N S label A ∧ agreement N x A)
        (ppsCost N) (rootCost N x + tableCost N V x) := by
  exact SignedParsimony.exact_boundary_tables N hN S label valid x hx

theorem binary_boundary_table (N : Network) (hN : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    BoundaryTables N binaryStates label (binaryTable N label) := by
  exact SignedParsimony.binary_boundary_table N hN label valid

theorem binary_signed_exact (N : Network) (hN : SemiSimplex N) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) (x : Assignment) :
    ∃ minimum : ℕ,
      attainableMinimum
        (fun A => validLineage N binaryStates label A ∧ agreement N (completeBits N label x) A)
        (ppsCost N) minimum ∧
      (signedReduction N label).eval x = 2 * (minimum : ℤ) := by
  exact SignedParsimony.binary_signed_exact N hN label valid x

theorem balanced_iff_metric_representation (E : Energy) :
    Balanced E ↔ MetricRepresentation E := by
  exact SignedParsimony.balanced_iff_metric_representation E

theorem branch_on_balance_deletion (E : Energy) (D : Finset Arc) (hD : D ⊆ E.edges)
    (hbalance : Balanced (removeEdges E D)) :
    ∃ U : Finset ℕ, U ⊆ E.vertices ∧ U.card ≤ D.card ∧
      ∀ pinned : Assignment, ∃ H : Energy, Balanced H ∧ H.vertices = E.vertices \ U ∧
        ∀ x, agreeOn U x pinned → E.eval x = H.eval x := by
  exact SignedParsimony.branch_on_balance_deletion E D hD hbalance

theorem negative_pairs_matching (N : Network) (hs : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    let E := signedReduction N label
    ∀ e ∈ E.edges, E.weight e < 0 → ∀ f ∈ E.edges, E.weight f < 0 →
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f := by
  exact SignedParsimony.negative_pairs_matching N hs label valid

theorem normal_unbalanced (N : Network) (hn : N.Normal) (hs : SemiSimplex N)
    (hr : N.reticulations.Nonempty) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    ¬ Balanced (signedReduction N label) := by
  exact SignedParsimony.normal_unbalanced N hn hs hr label valid

theorem tree_child_nonempty (N : Network) (t : N.TreeChild) (S : Finset ℕ)
    (label : Character) (A : Lineage) :
    sourceLineage N S label A ↔ validLineage N S label A := by
  exact SignedParsimony.tree_child_nonempty N t S label A

theorem metric_extension (R : Finset Row) (F : Finset Atom) (x : Bits) (h : satisfies R x) :
    ∃ z : Coloring, z.read = x ∧ metricCost R F z = baseline R F + mass x F := by
  exact SignedParsimony.metric_extension R F x h

theorem metric_projection (R : Finset Row) (F : Finset Atom) (z : Coloring)
    (bound : metricCost R F z ≤ baseline R F + F.card) :
    satisfies R z.read ∧ metricCost R F z = baseline R F + mass z.read F := by
  exact SignedParsimony.metric_projection R F z bound

theorem uniform_extension (N : Network) (S : Finset ℕ) (label : Character)
    (labels : ∀ v ∈ N.leaves, label v ∈ S)
    (A : Lineage) (h : sourceLineage N S label A) :
    ∃ z : Coloring, (∀ v ∈ N.nodes, decode S z v = A v) ∧
      uniformCost N S label z = shift N S label + ppsCost N A := by
  exact SignedParsimony.uniform_extension N S label labels A h

theorem uniform_projection (N : Network) (S : Finset ℕ) (label : Character)
    (labels : ∀ v ∈ N.leaves, label v ∈ S) (z : Coloring)
    (bound : uniformCost N S label z ≤ shift N S label + (fees N S).card) :
    sourceLineage N S label (decode S z) ∧
      shift N S label + ppsCost N (decode S z) ≤ uniformCost N S label z := by
  exact SignedParsimony.uniform_projection N S label labels z bound

theorem uniform_additive (N : Network) (b : N.Binary) (S : Finset ℕ)
    (a : ℕ) (ha : a ∈ S) (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S)
    (z : Coloring) :
    sourceLineage N S label (safeDecode N S label a z) ∧
    shift N S label + ppsCost N (safeDecode N S label a z) ≤ uniformCost N S label z ∧
    ∀ k e : ℕ, uniformCost N S label z ≤ shift N S label + k + e →
      ppsCost N (safeDecode N S label a z) ≤ k + e := by
  exact SignedParsimony.uniform_additive N b S a ha label labels z

theorem uniform_budget (N : Network) (b : N.Binary) (S : Finset ℕ) (sub : S.Nonempty)
    (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S) (k : ℕ) :
    (∃ A, sourceLineage N S label A ∧ ppsCost N A ≤ k) ↔
      ∃ z, uniformCost N S label z ≤ shift N S label + k := by
  exact SignedParsimony.uniform_budget N b S sub label labels k

theorem uniform_optimum (N : Network) (b : N.Binary) (S : Finset ℕ) (sub : S.Nonempty)
    (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S) :
    ∃ k, attainableMinimum (sourceLineage N S label) (ppsCost N) k ∧
      attainableMinimum (fun _ => True) (uniformCost N S label) (shift N S label + k) ∧
      ∀ z, uniformCost N S label z = shift N S label + k →
        sourceLineage N S label (decode S z) ∧ ppsCost N (decode S z) = k := by
  exact SignedParsimony.uniform_optimum N b S sub label labels

theorem uniform_size (N : Network) (b : N.Binary) (S : Finset ℕ) (sub : S.Nonempty)
    (label : Character) :
    (∑ r ∈ rows N S label, r.slots.card ^ 2) ≤
      17 * N.nodes.card * S.card ^ 2 + 4 * N.nodes.card + 16 * N.nodes.card * S.card ∧
    (fees N S).card ≤ N.nodes.card * S.card := by
  exact SignedParsimony.uniform_size N b S sub label

theorem common_tables (N : Network) (hN : SemiSimplex N) (S : Finset ℕ)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ S) :
    (∀ A, validLineage N S label A → ∃ x, rootedLabeling N S label x ∧ agreement N x A) ∧
    ∃ V : ℕ → ℕ → ℕ → ℕ, BoundaryTables N S label V ∧
      ∀ x, rootedLabeling N S label x →
        attainableMinimum (fun A => validLineage N S label A ∧ agreement N x A)
          (ppsCost N) (rootCost N x + tableCost N V x) := by
  exact SignedParsimony.common_tables N hN S label valid

theorem table_shape (N : Network) (S : Finset ℕ) (label : Character)
    (V : ℕ → ℕ → ℕ → ℕ) (table : BoundaryTables N S label V)
    (h a b : ℕ) (hh : h ∈ N.reticulations) (ha : a ∈ S) (hb : b ∈ S) :
    V h a b = V h b a ∧ V h a b ≤ V h a a ∧ V h a a ≤ V h a b + 1 := by
  exact SignedParsimony.table_shape N S label V table h a b hh ha hb

theorem binary_budget (N : Network) (hN : SemiSimplex N) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) (k : ℕ) :
    (∃ A, validLineage N binaryStates label A ∧ ppsCost N A ≤ k) ↔
      ∃ x, (signedReduction N label).eval x ≤ 2 * (k : ℤ) := by
  exact SignedParsimony.binary_budget N hN label valid k

theorem balance_rules (N : Network) (hs : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    Balanced (signedReduction N label) ↔ ∃ p, flipRules N label p := by
  exact SignedParsimony.balance_rules N hs label valid

theorem disjoint_balance (N : Network) (hs : SemiSimplex N) (hg : disjointGalls N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    Balanced (signedReduction N label) ↔ ∀ h ∈ N.reticulations, near N h := by
  exact SignedParsimony.disjoint_balance N hs hg label valid

theorem positive_switch (E : Energy) (h : Balanced E) :
    ∃ (p : Assignment) (H : Energy) (c : ℤ),
      H.vertices = E.vertices ∧ H.offset = 0 ∧
      (∀ e, H.weight e = |E.weight e|) ∧ (∀ v b, 0 ≤ H.unary v b) ∧
      ∀ x, E.eval (flipped p x) = c + H.eval x := by
  exact SignedParsimony.positive_switch E h

theorem ternary_representation (E : Energy) :
    (∀ z : Cover, E.eval z.bits ≤ correction E + coverCost E z) ∧
    ∀ x : Assignment, ∃ z, z.visible = paint ∘ x ∧ z.bits = x ∧
      E.eval x = correction E + coverCost E z := by
  exact SignedParsimony.ternary_representation E

theorem branch_on_vertices (E : Energy) (U : Finset ℕ) (hu : U ⊆ E.vertices)
    (p : Assignment) (hp : ∀ e ∈ E.edges, e.1 ∉ U → e.2 ∉ U →
      (p e.1 ≠ p e.2 ↔ E.weight e < 0)) (pinned : Assignment) :
    ∃ H : Energy, Balanced H ∧ H.vertices = E.vertices \ U ∧
      ∀ x, agreeOn U x pinned → E.eval x = H.eval x := by
  exact SignedParsimony.branch_on_vertices E U hu p hp pinned

theorem deletion_subdivision (E : Energy) (k : ℕ) :
    (∃ D, D ⊆ E.edges ∧ D.card ≤ k ∧ Balanced (removeEdges E D)) ↔
    ∃ p middle, bipartiteCost E p middle ≤ k := by
  exact SignedParsimony.deletion_subdivision E k

end SignedParsimonyChallenge
