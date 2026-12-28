import Mathlib

/-!
Definitions for the source-reviewed CycleBME proof draft.

A `CladeSystem` records the finite leaf-set representation of a full binary
rooted tree. Its fields are the standard Kraft, laminarity, and ancestor-count
properties; they are not an assertion of the new packing bound. The manuscript
states explicitly that translation from an adjacency-list binary tree into this
standard rooted-clade interface is background, not implemented here.
-/

namespace CycleBME

open scoped BigOperators

noncomputable section

/-- Probability of following a prescribed binary path of `d` edges. -/
def dyadic (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d

/-- All four quadrants of the two oriented splits are nonempty. -/
def Incompatible {α : Type*} [DecidableEq α]
    (X A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧
    (B \ A).Nonempty ∧ (X \ (A ∪ B)).Nonempty

/-- The standard finite clade interface for one rooted binary component. -/
structure CladeSystem (α : Type*) [DecidableEq α] where
  leaves : Finset α
  nodes : Finset (Finset α)
  depth : α → ℕ
  node_subset : ∀ U ∈ nodes, U ⊆ leaves
  laminar : ∀ U ∈ nodes, ∀ V ∈ nodes,
    Disjoint U V ∨ U ⊆ V ∨ V ⊆ U
  kraft : ∑ x ∈ leaves, dyadic (depth x) = 1
  ancestor_count : ∀ x ∈ leaves,
    (nodes.filter (fun U => x ∈ U)).card = depth x + 1

/-- Clade mass is its actual sum of descendant-leaf probabilities. -/
def CladeSystem.mass {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (U : Finset α) : ℝ :=
  ∑ x ∈ A.leaves, if x ∈ U then dyadic (A.depth x) else 0

/-- Expected depth under fair independent binary branching. -/
def CladeSystem.expectedDepth {α : Type*} [DecidableEq α]
    (A : CladeSystem α) : ℝ :=
  ∑ x ∈ A.leaves, (A.depth x : ℝ) * dyadic (A.depth x)

/-- The exact weight of a finite relation between two clade systems. -/
def pairMass {α : Type*} [DecidableEq α]
    (A B : CladeSystem α) (R : Finset α → Finset α → Prop) : ℝ := by
  classical
  exact ∑ U ∈ A.nodes, A.mass U *
    ∑ V ∈ B.nodes, if R U V then B.mass V else 0

/-- Every distinct admitted pair gives an incompatible split. -/
def PairwiseIncompatiblePairs {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop) : Prop :=
  ∀ U ∈ A.nodes, ∀ V ∈ B.nodes, R U V →
  ∀ U' ∈ A.nodes, ∀ V' ∈ B.nodes, R U' V' →
  (U ≠ U' ∨ V ≠ V') → Incompatible X (U ∪ V) (U' ∪ V')

/-- The weaker exact hypothesis of the two-component packing lemma. -/
def NoNestedUnions {α : Type*} [DecidableEq α]
    (A B : CladeSystem α) (R : Finset α → Finset α → Prop) : Prop :=
  ∀ U ∈ A.nodes, ∀ V ∈ B.nodes, R U V →
  ∀ U' ∈ A.nodes, ∀ V' ∈ B.nodes, R U' V' →
  (U ≠ U' ∨ V ≠ V') → ¬ (U ∪ V ⊆ U' ∪ V')

/-- Published low-cut formula in the normalization used in this package. -/
def cutDeficit (w : ℝ) : ℝ := max 0 (2 - w)

/-- Explicit bound for one pairwise incompatible family. -/
def familyBound (n h : ℕ) : ℝ :=
  3 * (h : ℝ) + 4 + (n : ℝ) * dyadic h

/-- Uniform finite-size lower certificate; the odd singleton costs at most one. -/
def cycleLower (n h : ℕ) : ℝ :=
  2 * (n : ℝ) - 2 * familyBound n h - 1

end
end CycleBME

namespace CycleBMEChallenge
open CycleBME
open scoped BigOperators
noncomputable section

theorem depth_times_mass_le_one (r : ℕ) :
    (r : ℝ) * dyadic r ≤ 1 := by
  sorry

theorem depth_pointwise (d h : ℕ) :
    (d : ℝ) * dyadic d ≤ (h : ℝ) * dyadic d + dyadic h := by
  sorry

theorem expected_depth_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (h : ℕ) :
    A.expectedDepth ≤ (h : ℝ) + (A.leaves.card : ℝ) * dyadic h := by
  sorry

theorem total_clade_mass {α : Type*} [DecidableEq α]
    (A : CladeSystem α) :
    (∑ U ∈ A.nodes, A.mass U) = 1 + A.expectedDepth := by
  sorry

theorem total_clade_mass_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (h : ℕ) :
    (∑ U ∈ A.nodes, A.mass U) ≤
      (h : ℝ) + 1 + (A.leaves.card : ℝ) * dyadic h := by
  sorry

theorem disjoint_clade_mass_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (F : Finset (Finset α))
    (hd : (F : Set (Finset α)).Pairwise Disjoint) :
    (∑ U ∈ F, A.mass U) ≤ 1 := by
  sorry

theorem monochromatic_far_sides_compatible {α : Type*} [DecidableEq α]
    (X A B L R : Finset α) (hX : X = L ∪ R)
    (hA : A ⊆ X) (hB : B ⊆ X)
    (hAR : Disjoint A R ∨ R ⊆ A)
    (hBL : Disjoint B L ∨ L ⊆ B) : ¬ Incompatible X A B := by
  sorry

theorem common_boundary_vertex {ι α ν : Type*}
    [DecidableEq ι] [DecidableEq α] [DecidableEq ν]
    (I : Finset ι) (X : Finset α) (S : ι → Finset α) (B : ι → Finset ν)
    (hsub : ∀ i ∈ I, S i ⊆ X)
    (hne : ∀ i ∈ I, (B i).Nonempty)
    (hinc : (I : Set ι).Pairwise (fun i j => Incompatible X (S i) (S j)))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, Disjoint (B i) (B j) →
      ∃ L R : Finset α, X = L ∪ R ∧
        (Disjoint (S i) R ∨ R ⊆ S i) ∧
        (Disjoint (S j) L ∨ L ⊆ S j))
    (hhelly : (∀ i ∈ I, (B i).Nonempty) →
      (I : Set ι).Pairwise (fun i j => ¬ Disjoint (B i) (B j)) →
      ∃ v, ∀ i ∈ I, v ∈ B i) :
    ∃ v, ∀ i ∈ I, v ∈ B i := by
  sorry

theorem endpoint_union {α : Type*} [DecidableEq α]
    (S U V M : Finset α) (hc : S ⊆ (U ∪ V) ∪ M)
    (hU : U ⊆ S) (hV : V ⊆ S) (hm : Disjoint S M) : S = U ∪ V := by
  sorry

theorem reanchor_product (a b : ℕ) (w p q : ℝ)
    (hw : w = 2 - dyadic (a + b))
    (hp : p = dyadic a) (hq : q = dyadic b) :
    cutDeficit w = p * q := by
  sorry

theorem reanchor_low_cut {α : Type*} [DecidableEq α]
    (S U V M : Finset α) (a b : ℕ) (w p q : ℝ)
    (hc : S ⊆ (U ∪ V) ∪ M) (hU : U ⊆ S) (hV : V ⊆ S)
    (hm : Disjoint S M) (hw : w = 2 - dyadic (a + b))
    (hp : p = dyadic a) (hq : q = dyadic b) :
    S = U ∪ V ∧ cutDeficit w = p * q := by
  sorry

theorem second_clades_disjoint {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R)
    {U V V' : Finset α} (hU : U ∈ A.nodes)
    (hV : V ∈ B.nodes) (hV' : V' ∈ B.nodes)
    (hR : R U V) (hR' : R U V') (hne : V ≠ V') :
    Disjoint V V' := by
  sorry

theorem no_nested_pair_mass_bound {α : Type*} [DecidableEq α]
    (A B : CladeSystem α) (R : Finset α → Finset α → Prop)
    (hi : NoNestedUnions A B R) :
    pairMass A B R ≤ ∑ U ∈ A.nodes, A.mass U := by
  sorry

theorem pair_mass_bound {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R) :
    pairMass A B R ≤ ∑ U ∈ A.nodes, A.mass U := by
  sorry

theorem pair_mass_quantitative {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R) (n h : ℕ)
    (hN : A.leaves.card ≤ n) :
    pairMass A B R ≤ (h : ℝ) + 1 + (n : ℝ) * dyadic h := by
  sorry

theorem three_branch_family_bound {α : Type*} [DecidableEq α]
    (X : Finset α) (A B C : CladeSystem α)
    (RAB RBC RCA : Finset α → Finset α → Prop)
    (hAB : PairwiseIncompatiblePairs X A B RAB)
    (hBC : PairwiseIncompatiblePairs X B C RBC)
    (hCA : PairwiseIncompatiblePairs X C A RCA)
    (n h : ℕ) (hN : A.leaves.card + B.leaves.card + C.leaves.card ≤ n)
    (s : ℝ) (hs : s ≤ 1 + pairMass A B RAB + pairMass B C RBC +
      pairMass C A RCA) :
    s ≤ familyBound n h := by
  sorry

theorem cut_ge_two_sub_deficit (w : ℝ) : 2 - cutDeficit w ≤ w := by
  sorry

theorem singleton_deficit_bound (w : ℝ) (hw : 1 ≤ w) :
    cutDeficit w ≤ 1 := by
  sorry

theorem cycle_from_two_classes_remainder (n h : ℕ) (F d₁ d₂ d₃ η : ℝ)
    (hscore : 2 * (n : ℝ) - (d₁ + d₂ + d₃) ≤ F)
    (h1 : d₁ ≤ familyBound n h) (h2 : d₂ ≤ familyBound n h)
    (h3 : d₃ ≤ η) :
    2 * (n : ℝ) - 2 * familyBound n h - η ≤ F := by
  sorry

theorem cycle_from_two_classes (n h : ℕ) (F d₁ d₂ d₃ : ℝ)
    (hscore : 2 * (n : ℝ) - (d₁ + d₂ + d₃) ≤ F)
    (h1 : d₁ ≤ familyBound n h) (h2 : d₂ ≤ familyBound n h)
    (h3 : d₃ ≤ 1) : cycleLower n h ≤ F := by
  sorry

theorem cycle_ratio_bound (n h : ℕ) (hn : 0 < n) (F : ℝ)
    (hF : cycleLower n h ≤ F) :
    2 - 2 * dyadic h - (6 * (h : ℝ) + 9) / (n : ℝ) ≤ F / (n : ℝ) := by
  sorry

theorem cycle_epsilon (n h : ℕ) (hn : 0 < n) (F ε : ℝ)
    (hF : cycleLower n h ≤ F)
    (hu : F ≤ 2 * ((n : ℝ) - 1))
    (he1 : 2 * dyadic h < ε / 2)
    (he2 : (6 * (h : ℝ) + 9) / (n : ℝ) < ε / 2) :
    2 - ε < F / (n : ℝ) ∧ F / (n : ℝ) < 2 := by
  sorry

theorem cycle_ratio_tendsto (F : ℕ → ℝ)
    (hl : ∀ n ≥ 3, ∀ h, cycleLower n h ≤ F n)
    (hu : ∀ n ≥ 3, F n ≤ 2 * ((n : ℝ) - 1)) :
    Filter.Tendsto (fun n : ℕ => F n / (n : ℝ)) Filter.atTop (nhds 2) := by
  sorry

theorem weighted_deficit_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (δ weight : ι → ℝ) (a C : ℝ)
    (hδ : ∀ i ∈ I, 0 ≤ δ i)
    (hweight : ∀ i ∈ I, weight i ≤ a) (ha : 0 ≤ a)
    (hC : ∑ i ∈ I, δ i ≤ C) :
    (∑ i ∈ I, weight i * δ i) ≤ a * C := by
  sorry

theorem weighted_class_cut_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (w weight : ι → ℝ) (a C : ℝ)
    (hweight : ∀ i ∈ I, 0 ≤ weight i)
    (hmax : ∀ i ∈ I, weight i ≤ a) (ha : 0 ≤ a)
    (hC : ∑ i ∈ I, cutDeficit (w i) ≤ C) :
    2 * (∑ i ∈ I, weight i) - a * C ≤ ∑ i ∈ I, weight i * w i := by
  sorry

theorem weighted_split_certificate {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (K : Finset κ) (I : κ → Finset ι) (w weight : ι → ℝ)
    (a : κ → ℝ) (C F : ℝ)
    (hweight : ∀ c ∈ K, ∀ i ∈ I c, 0 ≤ weight i)
    (hmax : ∀ c ∈ K, ∀ i ∈ I c, weight i ≤ a c)
    (ha : ∀ c ∈ K, 0 ≤ a c)
    (hC : ∀ c ∈ K, ∑ i ∈ I c, cutDeficit (w i) ≤ C)
    (hscore : F = 2 * (∑ c ∈ K, ∑ i ∈ I c, weight i * w i)) :
    4 * (∑ c ∈ K, ∑ i ∈ I c, weight i) -
      2 * C * (∑ c ∈ K, a c) ≤ F := by
  sorry

end
end CycleBMEChallenge
