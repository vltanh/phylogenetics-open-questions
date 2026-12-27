module

public import TreeThresholds.Trees
public import TreeThresholds.Heredity
public import TreeThresholds.Intervals
public import TreeThresholds.Unique
public import TreeThresholds.Obstruction

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Proof

universe u

section
variable {X : Type*} [DecidableEq X]

theorem residual_tests (i : Input X) (μ : Profile X) (h : Admissible i μ) :
    Residual i := by
  exact Proof.residual_tests i μ h

end

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem tuple_profile (i : Input X) (hc : i.comparable = ∅) (hr : Residual i) :
    Admissible i (seedProfile i) := by
  exact Proof.tuple_profile i hc hr

end

section
variable {X V : Type*}

theorem unique_iff_least (G : Diagram X V) (p : Label X) (v : V) :
    (G.Minimal p v ∧ ∀ w, G.Minimal p w → w = v) ↔ G.Least p v := by
  exact Proof.unique_iff_least G p v

end

section
variable {X : Type u} [Fintype X] [DecidableEq X] {V : Type*}

theorem local_criterion (G : Diagram X V) (i : Input X) :
    G.Realizes i ↔ G.Expands i := by
  exact Proof.local_criterion G i

theorem class_criterion (i : Input X) (N : Diagram X V → Prop) :
    (∃ G, N G ∧ G.Realizes i) ↔
      Residual i ∧ ∃ μ, Admissible i μ ∧ ∃ C l G, N G ∧ G.Local i μ C l := by
  exact Proof.class_criterion i N

end

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem family_criterion (i : Input X) (N : ∀ n, Diagram X (Fin n) → Prop) :
    (∃ n G, N n G ∧ G.Realizes i) ↔
      Residual i ∧ ∃ μ, Admissible i μ ∧ ∃ n C l G, N n G ∧ G.Local i μ C l := by
  exact Proof.family_criterion i N

theorem spectrum_criterion (i : Input X) (N : Family X) :
    (∃ n G, N n G ∧ G.Realizes i) ↔
      Residual i ∧ ∃ μ ∈ spectrum N (domain i), Tests i (fun p q => μ p ⊆ μ q) := by
  exact Proof.spectrum_criterion i N

theorem spectrum_bound (N : Family X) :
    ∃ B : ℕ, ∀ U μ, μ ∈ spectrum N U → ∃ n ≤ B, Allows N U μ n := by
  exact Proof.spectrum_bound N

theorem complete_query (N : Family X) (U : Finset (Label X)) (μ : Profile X)
    (s : Shape U μ) :
    μ ∈ spectrum N U ↔ ∃ n G, N n G ∧ G.Realizes (fullInput U μ) := by
  exact Proof.complete_query N U μ s

end

theorem simulation_primitive : Primrec (fun a : ℕ × ℕ => simulation a.1 a.2) := by
  exact Proof.simulation_primitive

theorem delayed_iff (e : ℕ) : delayedQuery e ↔ ∃ m, simulation e m = true := by
  exact Proof.delayed_iff e

theorem no_uniform_test : ¬ ComputablePred delayedQuery := by
  exact Proof.no_uniform_test

theorem no_computable_bound :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ e, delayedQuery e →
      ∃ k ≤ f e, ∃ G, delayed (e+4) k G ∧ G.Realizes (overlap e) := by
  exact Proof.no_computable_bound

section
variable {X : Type u} [Fintype X] [DecidableEq X] {V : Type*}

theorem bounded_projection (i : Input X) (k : ℕ) (G : Diagram X V) (root : G.Rooted)
    (bound : G.DegreeBound k) (r : G.Realizes i) :
    ∃ μ, Admissible i μ ∧ Good i μ k univ := by
  exact Proof.bounded_projection i k G root bound r

end

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem build_network (i : Input X) (μ : Profile X) (k : ℕ)
    (a : Admissible i μ) (top : Good i μ k univ) : BoundedRealization i k := by
  exact Proof.build_network i μ k a top

theorem branch_criterion (i : Input X) (k : ℕ) :
    BoundedRealization i k ↔ ∃ μ, Admissible i μ ∧ Good i μ k univ := by
  exact Proof.branch_criterion i k

theorem table_criterion (i : Input X) (μ : Profile X) (k : ℕ) :
    Good i μ k univ ↔ CoverTable i μ k := by
  exact Proof.table_criterion i μ k

theorem limited_criterion (i : Input X) (k : ℕ) :
    Limited i k ↔ Residual i ∧ ∃ μ, Admissible i μ ∧ CoverTable i μ k := by
  exact Proof.limited_criterion i k

end

section
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

theorem canonical_cover (i : Input X) (hc : i.comparable = ∅) :
    Residual i ↔ BoundedRealization i (Fintype.card (Finset X)) := by
  exact Proof.canonical_cover i hc

end

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem independent_covers (i : Input X) (μ : Profile X) (k : ℕ) :
    Good i μ k univ ↔ (univ : Finset X).Nonempty ∧
      ∀ s : Finset X, s.Nonempty → ClosedAt i μ s →
        ∃ B : Finset (Finset X), B.card ≤ k ∧
          (∀ t ∈ B, t ⊂ s ∧ t.Nonempty ∧ ClosedAt i μ t) ∧ Fits i μ s B := by
  exact Proof.independent_covers i μ k

theorem binary_size (i : Input X) (h : BoundedRealization i 2) :
    ∃ (V : Type u) (_ : Fintype V) (G : Diagram X V),
      Fintype.card V + 2 * Fintype.card X + 1 ≤ 2 * 2 ^ Fintype.card X ∧
        G.Binary ∧ G.Realizes i := by
  exact Proof.binary_size i h

theorem binary_criterion (i : Input X) :
    BinaryRealization i ↔ ∃ μ, Admissible i μ ∧ Good i μ 2 univ := by
  exact Proof.binary_criterion i

theorem binary_static (i : Input X) :
    BinaryRealization i ↔ Residual i ∧ ∃ μ, Admissible i μ ∧ CoverTable i μ 2 := by
  exact Proof.binary_static i

theorem pair_table (i : Input X) (μ : Profile X) (a : Admissible i μ)
    (all : ∀ p, Support i p) : Good i μ 2 univ ↔ PairTable i μ := by
  exact Proof.pair_table i μ a all

theorem binary_pairs (i : Input X) (all : ∀ p, Support i p) :
    BinaryRealization i ↔ ∃ μ, Admissible i μ ∧ PairTable i μ := by
  exact Proof.binary_pairs i all

theorem binary_lower (i : Input X) (μ : Profile X) (a : Admissible i μ)
    (all : ∀ p, Support i p) (m : ℕ) (h : BinaryAt i μ m) :
    2 * (univ.image μ).card + 1 ≤ m + 2 * Fintype.card X := by
  exact Proof.binary_lower i μ a all m h

theorem binary_optimum (i : Input X) (μ : Profile X) (a : Admissible i μ)
    (all : ∀ p, Support i p) (t : PairTable i μ) :
    ∃ m, BinaryAt i μ m ∧ m + 2 * Fintype.card X = 2 * (univ.image μ).card + 1 := by
  exact Proof.binary_optimum i μ a all t

theorem quadratic_bound (i : Input X) (all : ∀ p, Support i p) :
    BinaryRealization i ↔ BinaryBounded i (Fintype.card X * (Fintype.card X - 1) + 1) := by
  exact Proof.quadratic_bound i all

end

theorem sharp_binary (n : ℕ) (hn : 0 < n) :
    ∃ i : Input (Fin n), (∀ p, Support i p) ∧ BinaryBounded i (n * (n - 1) + 1) ∧
      ¬ BinaryBounded i (n * (n - 1)) := by
  exact Proof.sharp_binary n hn

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem lca_comparisons (T : RankedTree X) (d : X → X → ℕ) (i : Input X)
    (k : Encodes T d) : SatisfiesTree i T ↔ SatisfiesDistance i d := by
  exact Proof.lca_comparisons T d i k

end

section
variable {X : Type*}

theorem thresholds_equivalent_to_distances [Fintype X] [DecidableEq X] [Nonempty X]
    (i : Input X) (h : Nat) :
    (∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e) ↔
      ∃ d, Ultrametric d h ∧ SatisfiesDistance i d := by
  exact Proof.thresholds_equivalent_to_distances i h

theorem tree_equivalent_to_distances [Fintype X] [DecidableEq X] [Nonempty X]
    (i : Input X) (h : Nat) :
    (∃ t : RankedTree X, SatisfiesTree i t ∧ t.rank univ ≤ h) ↔
      ∃ d, Ultrametric d h ∧ SatisfiesDistance i d := by
  exact Proof.tree_equivalent_to_distances i h

theorem nonrecursive_tree_criterion [Fintype X] [DecidableEq X] [Nonempty X]
    (i : Input X) :
    (∃ t : RankedTree X, SatisfiesTree i t) ↔
      ∃ e, ThresholdLaws e (Fintype.card X - 1) ∧ ThresholdConstraints i e := by
  exact Proof.nonrecursive_tree_criterion i

end

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem final_round (i : Input X) (h : ℕ) :
    ∀ t x y, Derive i h (Saturated i h) t x y → Saturated i h t x y := by
  exact Proof.final_round i h

theorem saturation_decides (i : Input X) (h : ℕ) :
    Safe i (Saturated i h) ↔ ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e := by
  exact Proof.saturation_decides i h

end

section
variable {X : Type*}

theorem least_threshold_model [Fintype X] [DecidableEq X] [Nonempty X]
    (i : Input X) (h : Nat)
    (feasible : ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e) :
    ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e ∧
      ∀ f, ThresholdLaws f h → ThresholdConstraints i f →
        ∀ t x y, e t x y → f t x y := by
  exact Proof.least_threshold_model i h feasible

theorem greatest_bounded_ultrametric [Fintype X] [DecidableEq X] [Nonempty X]
    (i : Input X) (h : Nat)
    (feasible : ∃ d, Ultrametric d h ∧ SatisfiesDistance i d) :
    ∃ d, Greatest i h d := by
  exact Proof.greatest_bounded_ultrametric i h feasible

end

section
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

theorem tree_by_saturation (i : Input X) :
    (∃ t : RankedTree X, SatisfiesTree i t) ↔ Safe i (Saturated i (Fintype.card X - 1)) := by
  exact Proof.tree_by_saturation i

end

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem tree_graph_iff (i : Input X) :
    TreeRealization i ↔ ∃ T : RankedTree X, SatisfiesTree i T := by
  exact Proof.tree_graph_iff i

theorem saturation_trees [Nonempty X] (i : Input X) :
    TreeRealization i ↔ Safe i (Saturated i (Fintype.card X - 1)) := by
  exact Proof.saturation_trees i

end

section
variable {X : Type*} [DecidableEq X]

theorem lower_greatest (i : Input X) (h k : ℕ) (d : X → X → ℕ) (hg : Greatest i h d)
    (lower : ∀ x y, x ≠ y → k < d x y) (hk : k ≤ h) :
    Greatest i (h-k) (fun x y => d x y - k) := by
  exact Proof.lower_greatest i h k d hg lower hk

end

section
variable {X : Type*}

theorem minimum_height_from_greatest [Fintype X] [DecidableEq X] [Nonempty X]
    (i : Input X) (h m : Nat)
    (d : X → X → Nat) (hg : Greatest i h d)
    (lower : ∀ x y, x ≠ y → m ≤ d x y)
    (attained : ∃ x y, x ≠ y ∧ d x y = m) :
    Greatest i (h + 1 - m) (fun x y => d x y - (m - 1)) ∧
      ∀ t : RankedTree X, SatisfiesTree i t → h + 1 - m ≤ t.rank univ := by
  exact Proof.minimum_height_from_greatest i h m d hg lower attained

end

section
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem height_rank (i : Input X) (t : RankedTree X) (ht : SatisfiesTree i t) :
    Rises t univ (Longest t univ) ∧
      (∀ n, Rises t univ n → n ≤ Longest t univ) ∧
      Longest t univ ≤ t.rank univ ∧
      ∃ u : RankedTree X, u.clusters = t.clusters ∧ SatisfiesTree i u ∧
        u.rank univ = Longest t univ := by
  exact Proof.height_rank i t ht

theorem singleton_height (t : RankedTree X) (h : Fintype.card X = 1) :
    t.rank univ = 0 := by
  exact Proof.singleton_height t h

theorem one_pass (i : Input X) (h : ℕ) (many : 1 < Fintype.card X)
    (ok : Safe i (Saturated i h)) :
    ∃ d m, Saturated i h = OfDistance d ∧ Greatest i h d ∧
      (∀ x y, x ≠ y → m ≤ d x y) ∧ (∃ x y, x ≠ y ∧ d x y = m) ∧
      Greatest i (h+1-m) (fun x y => d x y - (m-1)) ∧
      (∃ T : RankedTree X, Encodes T (fun x y => d x y - (m-1)) ∧
        SatisfiesTree i T ∧ Longest T univ = h+1-m) ∧
      ∀ t : RankedTree X, SatisfiesTree i t → h+1-m ≤ Longest t univ := by
  exact Proof.one_pass i h many ok

end

end TreeThresholdsDraft
