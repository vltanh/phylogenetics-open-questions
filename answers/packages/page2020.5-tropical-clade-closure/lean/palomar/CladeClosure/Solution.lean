import CladeClosure

namespace CladeClosureChallenge

open CladeClosure

variable {I X K R V : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]
  [Fintype R] [Nonempty R] [DecidableEq R] [Fintype V]

theorem tropical_ultrametric (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (weights : I → ℝ) :
    IsUltrametric (tropical U weights) := by
  exact CladeClosure.tropical_ultrametric U hU weights

theorem canonical_is_greatest_normalized (U : I → Dissimilarity X)
    {C : Finset X} (hC : HasPair C) :
    height (canonical U C hC) C hC = 0 ∧
      ∀ weights a b, height (tropical U weights) C hC ≤ 0 →
        tropical U weights a b ≤ canonical U C hC a b := by
  exact CladeClosure.canonical_is_greatest_normalized U hC

theorem normalized_le_canonical (U : I → Dissimilarity X) (weights : I → ℝ)
    {C : Finset X} (hC : HasPair C) (a b : X) :
    tropical U weights a b - height (tropical U weights) C hC ≤ canonical U C hC a b := by
  exact CladeClosure.normalized_le_canonical U weights hC a b

theorem separation_maximum (U : I → Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) (weights : I → ℝ) :
    separation (tropical U weights) C hC hproper ≤
      separation (canonical U C hC) C hC hproper := by
  exact CladeClosure.separation_maximum U hC hproper weights

theorem clade_iff_positive_separation (u : Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    IsClade u C ↔ 0 < separation u C hC hproper := by
  exact CladeClosure.clade_iff_positive_separation u hC hproper

theorem treeClosure_is_clade (u : Dissimilarity X) (hu : IsUltrametric u)
    (C : Finset X) : IsClade u (treeClosure u C) := by
  exact CladeClosure.treeClosure_is_clade u hu C

theorem treeClosure_minimal (u : Dissimilarity X) {C D : Finset X}
    (hD : IsClade u D) (hCD : C ⊆ D) : treeClosure u C ⊆ D := by
  exact CladeClosure.treeClosure_minimal u hD hCD

theorem hullClosure_extensive (U : I → Dissimilarity X) (C : Finset X) :
    C ⊆ hullClosure U C := by
  exact CladeClosure.hullClosure_extensive U C

theorem hullClosure_mono (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C D : Finset X} (hCD : C ⊆ D) :
    hullClosure U C ⊆ hullClosure U D := by
  exact CladeClosure.hullClosure_mono U hU hCD

theorem hullClosure_idempotent (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (C : Finset X) :
    hullClosure U (hullClosure U C) = hullClosure U C := by
  exact CladeClosure.hullClosure_idempotent U hU C

theorem realizable_iff_hullClosure (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ weights, IsClade (tropical U weights) C) ↔ hullClosure U C = C := by
  exact CladeClosure.realizable_iff_hullClosure U hU hC

theorem clade_hull_characterization (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ weights, IsClade (tropical U weights) C) ↔
      ∃ D : I → Finset X, (∀ j, IsClade (U j) (D j)) ∧
        ∀ x, x ∈ C ↔ ∀ j, x ∈ D j := by
  exact CladeClosure.clade_hull_characterization U hU hC

theorem realizability_topology_invariant (U V : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hV : ∀ j, IsUltrametric (V j))
    (hUV : ∀ j D, IsClade (U j) D ↔ IsClade (V j) D)
    {C : Finset X} (hC : HasPair C) :
    (∃ weights, IsClade (tropical U weights) C) ↔ (∃ weights, IsClade (tropical V weights) C) := by
  exact CladeClosure.realizability_topology_invariant U V hU hV hUV hC

theorem clade_in_hull_iff (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ w, InHull U w ∧ IsClade w C) ↔ hullClosure U C = C := by
  exact CladeClosure.clade_in_hull_iff U hU hC

theorem universal_iff_coatoms (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) :
    (∀ C : Finset X, ∃ weights, IsClade (tropical U weights) C) ↔
      ∀ a : X, ∃ j, IsClade (U j) (coatom a) := by
  exact CladeClosure.universal_iff_coatoms U hU

theorem universal_card_lower (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hcard : 3 ≤ Fintype.card X)
    (h : ∀ C : Finset X, ∃ weights, IsClade (tropical U weights) C) :
    Fintype.card X ≤ Fintype.card I := by
  exact CladeClosure.universal_card_lower U hU hcard h

theorem universal_formula [Nonempty X] (C : Finset X) (a b : X) :
    tropical coatomMetric (universalWeights C) a b = cladeMetric C a b := by
  exact CladeClosure.universal_formula C a b

theorem universal_family [Nonempty X] (C : Finset X) :
    IsClade (tropical coatomMetric (universalWeights C)) C := by
  exact CladeClosure.universal_family C

theorem disjoint_clade_obstruction {C D : Finset X}
    (hC : HasPair C) (hD : HasPair D) (hdisj : Disjoint C D) :
    let U : Bool → Dissimilarity X := fun j => if j then cladeMetric D else cladeMetric C
    (∃ weights, IsClade (tropical U weights) C) ∧ (∃ weights, IsClade (tropical U weights) D) ∧
      ¬∃ weights, IsClade (tropical U weights) C ∧ IsClade (tropical U weights) D := by
  exact CladeClosure.disjoint_clade_obstruction hC hD hdisj

theorem canonical_scan_bound (C : Finset X) :
    Fintype.card I * (internalPairs C).card +
        Fintype.card I * (Fintype.card X)^2 + (crossPairs C).card ≤
      (2 * Fintype.card I + 1) * (Fintype.card X)^2 := by
  exact CladeClosure.canonical_scan_bound (I := I) C

theorem cycle_criterion [Fintype V] (E : V → V → Prop) (w : V → V → ℝ) :
    (∃ x, EdgePotential E w x) ↔ NoPositiveSimpleCycles E w := by
  exact CladeClosure.cycle_criterion E w

theorem path_potential_bounds [Fintype V] (E : V → V → Prop)
    (w : V → V → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ a b, E a b → w a b ≤ B) (v : V) :
    0 ≤ pathPotential E w v ∧
      pathPotential E w v ≤ ((Fintype.card V : ℝ) - 1) * B := by
  exact CladeClosure.path_potential_bounds E w B hB hw v

theorem integer_relaxation [Fintype V] (E : V → V → Prop) (w : V → V → ℤ)
    (x : V → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : (Fintype.card V : ℝ) * ε < 1)
    (hx : ∀ a b, E a b → (w a b : ℝ) ≤ x b - x a + ε) :
    ∃ y, EdgePotential E (fun a b => (w a b : ℝ)) y := by
  exact CladeClosure.integer_relaxation E w x ε hε hsmall hx

theorem integer_strict_uniform [Fintype V] (E : V → V → Prop) (w : V → V → ℤ)
    (x : V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (Fintype.card V : ℝ) * δ ≤ 1)
    (hx : ∀ a b, E a b → (w a b : ℝ) < x b - x a) :
    ∃ y, EdgePotential E (fun a b => (w a b : ℝ) + δ) y := by
  exact CladeClosure.integer_strict_uniform E w x δ hδ hsmall hx

theorem matrix_cycle_characterization (A B : R → I → ℝ) (δ : ℝ) :
    (∃ x, MatrixMargin A B δ x) ↔
      ∃ σ : R → I, NoPositiveSimpleCycles (policyEdge σ) (policyWeight A B σ δ) := by
  exact CladeClosure.matrix_cycle_characterization A B δ

theorem exact_matrix_optimum [Nonempty R] (A B : R → I → ℝ) (δ : ℝ) :
    (∃ x, MatrixMargin A B δ x) ↔ δ ≤ matrixOptimum A B := by
  exact CladeClosure.exact_matrix_optimum A B δ

theorem matrix_optimum_attained [Nonempty R] (A B : R → I → ℝ) :
    ∃ x, MatrixMargin A B (matrixOptimum A B) x := by
  exact CladeClosure.matrix_optimum_attained A B

theorem strict_iff_positive_optimum [Nonempty R] (A B : R → I → ℝ) :
    (∃ x, StrictMatrix A B x) ↔ 0 < matrixOptimum A B := by
  exact CladeClosure.strict_iff_positive_optimum A B

theorem tropical_height (U : I → Dissimilarity X) (weights : I → ℝ)
    {C : Finset X} (hC : HasPair C) :
    height (tropical U weights) C hC = finiteMax (fun j => weights j + height (U j) C hC) := by
  exact CladeClosure.tropical_height U weights hC

theorem joint_margin_equivalence (U : I → Dissimilarity X) (Q : K → CladeQuery X)
    (weights : I → ℝ) (δ : ℝ) :
    (∀ k, δ ≤ separation (tropical U weights) (Q k).taxa (Q k).hasPair (Q k).proper) ↔
      MatrixMargin (jointA U Q) (jointB U Q) δ weights := by
  exact CladeClosure.joint_margin_equivalence U Q weights δ

theorem exact_joint_optimum [Fintype K] [Nonempty K] [DecidableEq I]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) (δ : ℝ) :
    (∃ weights, ∀ k, δ ≤ separation (tropical U weights) (Q k).taxa (Q k).hasPair (Q k).proper) ↔
      δ ≤ matrixOptimum (jointA U Q) (jointB U Q) := by
  exact CladeClosure.exact_joint_optimum U Q δ

theorem joint_realizability [Fintype K] [Nonempty K] [DecidableEq I]
    (U : I → Dissimilarity X) (Q : K → CladeQuery X) :
    (∃ weights, ∀ k, IsClade (tropical U weights) (Q k).taxa) ↔
      0 < matrixOptimum (jointA U Q) (jointB U Q) := by
  exact CladeClosure.joint_realizability U Q

theorem mixed_cycle_characterization (A B : R → I → ℝ) (strict : R → Bool) :
    (∃ x, MixedMatrix A B strict x) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ σ : R → I,
        NoPositiveSimpleCycles (policyEdge σ) (policyWeight (tiltedA A strict δ) B σ 0) := by
  exact CladeClosure.mixed_cycle_characterization A B strict

theorem coordinate_conditions_bridge (U : I → Dissimilarity X)
    (left right : R → X × X) (strict : R → Bool) (weights : I → ℝ) :
    CoordinateConditions left right strict (tropical U weights) ↔
      MixedMatrix (fun r j => U j (left r).1 (left r).2)
        (fun r j => U j (right r).1 (right r).2) strict weights := by
  exact CladeClosure.coordinate_conditions_bridge U left right strict weights

theorem weak_integer_iff_strict (A B : R → I → ℤ) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ((Fintype.card I : ℝ) + (Fintype.card R : ℝ)) * ε < 1) :
    (∃ x, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) 0 x) ↔
      ∃ x, StrictMatrix (fun r j => (A r j : ℝ) - ε) (fun r j => (B r j : ℝ)) x := by
  exact CladeClosure.weak_integer_iff_strict A B ε hε hsmall

theorem strictness_epsilon_valid (m q : ℕ) :
    0 < strictnessEpsilon m q ∧ strictnessEpsilon m q ≤ 1 ∧
      ((m : ℝ) + (q : ℝ)) * strictnessEpsilon m q < 1 := by
  exact CladeClosure.strictness_epsilon_valid m q

theorem integer_shift_no_ties (a b : ℤ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (a : ℝ) - ε ≠ (b : ℝ) := by
  exact CladeClosure.integer_shift_no_ties a b ε hε hε1

theorem strict_integer_iff_margin (A B : R → I → ℤ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : ((Fintype.card I : ℝ) + (Fintype.card R : ℝ)) * δ ≤ 1) :
    (∃ x, StrictMatrix (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) x) ↔
      ∃ x, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) δ x := by
  exact CladeClosure.strict_integer_iff_margin A B δ hδ hsmall

theorem sparse_bounded_witness (A B : R → I → Option ℤ) (W : ℤ) (hW : 0 ≤ W)
    (hA : ∀ r j a, A r j = some a → |a| ≤ W)
    (hB : ∀ r j b, B r j = some b → |b| ≤ W)
    (x : I → ℝ) (hx : SparseMatrix A B x) :
    ∃ y, SparseMatrix A B y ∧ ∀ j, 0 ≤ y j ∧
      y j ≤ (paddingBound (Fintype.card I) (Fintype.card R) W : ℝ) := by
  exact CladeClosure.sparse_bounded_witness A B W hW hA hB x hx

theorem padded_forces_span (A B : R → I → Option ℤ) (K M : ℤ) (hM : 0 < M)
    (x : I → ℝ)
    (hx : MatrixMargin (fun r j => (paddedA A M r j : ℝ))
      (fun r j => (paddedB B K M r j : ℝ)) 0 x) :
    ∀ k l, x k ≤ x l + (K : ℝ) := by
  exact CladeClosure.padded_forces_span A B K M hM x hx

theorem finite_padding_equivalence (A B : R → I → Option ℤ) (W M : ℤ)
    (hW : 0 ≤ W)
    (hA : ∀ r j a, A r j = some a → |a| ≤ W)
    (hB : ∀ r j b, B r j = some b → |b| ≤ W)
    (hrows : ∀ r, ∃ j b, B r j = some b)
    (hM : paddingBound (Fintype.card I) (Fintype.card R) W + W < M) :
    (∃ x, SparseMatrix A B x) ↔
      ∃ x, MatrixMargin (fun r j => (paddedA A M r j : ℝ))
        (fun r j => (paddedB B (paddingBound (Fintype.card I) (Fintype.card R) W) M r j : ℝ)) 0 x := by
  exact CladeClosure.finite_padding_equivalence A B W M hW hA hB hrows hM

theorem block_ultrametric {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ) (H : ℝ) (hH : 0 < H)
    (hS : IsUltrametric S) (hSH : ∀ r s, r ≠ s → H ≤ S r s)
    (hA : ∀ r, A r < H) (hB : ∀ r, B r < H) :
    IsUltrametric (blockMetric S A B) := by
  exact CladeClosure.block_ultrametric S A B H hH hS hSH hA hB

theorem block_no_equilateral {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ) (H : ℝ) (hH : 0 < H)
    (hS : NoEquilateral S) (hSH : ∀ r s, r ≠ s → H ≤ S r s)
    (hA : ∀ r, A r < H) (hB : ∀ r, B r < H) (hne : ∀ r, A r ≠ B r) :
    NoEquilateral (blockMetric S A B) := by
  exact CladeClosure.block_no_equilateral S A B H hH hS hSH hA hB hne

theorem block_positive {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ)
    (hS : ∀ r s, r ≠ s → 0 < S r s) (hA : ∀ r, 0 < A r) (hB : ∀ r, 0 < B r) :
    ∀ x y, x ≠ y → 0 < blockMetric S A B x y := by
  exact CladeClosure.block_positive S A B hS hA hB

theorem comb_skeleton_no_equilateral (n : ℕ) (H : ℝ) :
    NoEquilateral (combSkeleton n H) := by
  exact CladeClosure.comb_skeleton_no_equilateral n H

theorem encoded_margin (S : Dissimilarity R) (A B : R → I → ℝ)
    (hS : ∀ r s, S r s = S s r)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j ≤ S r s)
    (weights : I → ℝ) (r : R) :
    separation (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) weights)
      (cherryQuery r).taxa (cherryQuery r).hasPair (cherryQuery r).proper =
      rowMax B weights r - rowMax A weights r := by
  exact CladeClosure.encoded_margin S A B hS hB weights r

theorem encoded_joint_iff (S : Dissimilarity R) (A B : R → I → ℝ)
    (hS : ∀ r s, S r s = S s r)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j ≤ S r s) :
    (∃ weights, ∀ r, IsClade
      (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) weights)
      (cherryPair r)) ↔ ∃ weights, StrictMatrix A B weights := by
  exact CladeClosure.encoded_joint_iff S A B hS hB

theorem encoded_topology_iff (S : Dissimilarity R) (A B : R → I → ℝ)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j < S r s) (weights : I → ℝ) :
    MatchesBlockTopology S
      (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) weights) ↔
      StrictMatrix A B weights := by
  exact CladeClosure.encoded_topology_iff S A B hB weights

theorem integer_binary_encoding {q : ℕ} (A B : Fin q → I → ℤ)
    (W : ℤ) (hW : 0 ≤ W)
    (hA : ∀ r j, |A r j| ≤ W) (hB : ∀ r j, |B r j| ≤ W)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hsmall : ((Fintype.card I : ℝ) + (q : ℝ)) * ε < 1) :
    (∀ j, IsUltrametric (integerBlocks A B W ε j) ∧
      NoEquilateral (integerBlocks A B W ε j) ∧
      ∀ x y, x ≠ y → 0 < integerBlocks A B W ε j x y) ∧
    ((∃ weights, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) 0 weights) ↔
      ∃ weights, MatchesBlockTopology (combSkeleton q (2 * (W : ℝ) + 3))
        (tropical (integerBlocks A B W ε) weights)) := by
  exact CladeClosure.integer_binary_encoding A B W hW hA hB ε hε hε1 hsmall

end CladeClosureChallenge
