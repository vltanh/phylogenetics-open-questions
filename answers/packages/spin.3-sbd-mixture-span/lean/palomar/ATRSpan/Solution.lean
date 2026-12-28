import ATRSpan.Variable

/-! Matching canonical proofs; source-reviewed and uncompiled. -/
noncomputable section
open scoped BigOperators

namespace ATRSpanChallenge
open ATRSpan
variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]

/-- Theorem 7, nonsingular ATR linear span. -/
theorem mem_nonsingularPhyloSpan_iff [Nonempty ι] (π : κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    p ∈ nonsingularPhyloSpan π ↔ LinearConstraints π p := by
  exact ATRSpan.mem_nonsingularPhyloSpan_iff π hπ hs hk p

/-- Theorem 7, signed affine hull. -/
theorem signedATRMixture_iff [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) (p : Tensor ι κ) :
    SignedATRMixture π p ↔ SBDSpan.mass p = 1 ∧ LinearConstraints π p := by
  exact ATRSpan.signedATRMixture_iff π hπ hs hk p

/-- Theorem 7, complete linear invariants. -/
theorem linear_rule_complete [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ nonsingularPhyloSet π, L p = 0) ↔
      (∀ p, LinearConstraints π p → L p = 0) := by
  exact ATRSpan.linear_rule_complete π hπ hs hk L

/-- Theorem 7, actual-tree necessity. -/
theorem treeLaw_linearConstraints (π : κ → ℝ) (hs : ∑ a, π a = 1) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (hM : GoodTreeKernels π t M) :
    LinearConstraints π (treeLaw π t M) := by
  exact ATRSpan.treeLaw_linearConstraints π hs t M hM

/-- Lemma 8, centered basis. -/
theorem explicitBasis_mean (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a : κ) (j : {j : κ // j ≠ a}) :
    (∑ r, π r * explicitBasis π a j r) = 0 := by
  exact ATRSpan.explicitBasis_mean π hπ hs a j

/-- Lemma 8, orthonormality. -/
theorem explicitBasis_orthogonal (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a : κ) (i j : {j : κ // j ≠ a}) :
    (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r)) =
      if i = j then 1 else 0 := by
  exact ATRSpan.explicitBasis_orthogonal π hπ hs a i j

/-- Lemma 8, coordinate completeness. -/
theorem explicitBasis_complete (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (a r s : κ) :
    π s * (1 + ∑ j : {j : κ // j ≠ a}, explicitBasis π a j r * explicitBasis π a j s) =
      if r = s then 1 else 0 := by
  exact ATRSpan.explicitBasis_complete π hπ hs a r s

/-- Lemma 8, all cubic moments nonzero. -/
theorem explicitBasis_third_ne_zero (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (hc : 3 ≤ Fintype.card κ) (a : κ)
    (hmax : ∀ r, π r ≤ π a) (i j k : {j : κ // j ≠ a}) :
    (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r * explicitBasis π a k r)) ≠ 0 := by
  exact ATRSpan.explicitBasis_third_ne_zero π hπ hs hc a hmax i j k

/-- Lemma 8, unconditional good basis. -/
theorem exists_explicit_good_basis (π : κ → ℝ) (hπ : ∀ r, 0 < π r)
    (hs : ∑ r, π r = 1) (hc : 3 ≤ Fintype.card κ) :
    ∃ a : κ,
      (∀ j : {j : κ // j ≠ a}, ∑ r, π r * explicitBasis π a j r = 0) ∧
      (∀ i j : {j : κ // j ≠ a},
        (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r)) =
          if i = j then 1 else 0) ∧
      (∀ r s : κ,
        π s * (1 + ∑ j : {j : κ // j ≠ a}, explicitBasis π a j r * explicitBasis π a j s) =
          if r = s then 1 else 0) ∧
      (∀ i j k : {j : κ // j ≠ a},
        (∑ r, π r * (explicitBasis π a i r * explicitBasis π a j r * explicitBasis π a k r)) ≠ 0) := by
  exact ATRSpan.exists_explicit_good_basis π hπ hs hc

/-- Lemma 9, positive commuting witnesses. -/
theorem modeChoice_good (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f) (t : Shape)
    (mode : Shape.Edge t → Option J) (b : Shape.Edge t → Bool) :
    GoodTreeKernels π t (fun e => modeChoice π f j₀ (mode e) (b e)) := by
  exact ATRSpan.modeChoice_good π f j₀ hπ hs hm ho t mode b

/-- Lemma 9, exact tree finite differences. -/
theorem tree_mode_expansion (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J)
    (t : Shape) (mode : Shape.Edge t → Option J) :
    treeLaw π t (fun e => modeKernel π f (mode e)) =
      ∑ b : Shape.Edge t → Bool,
        (∏ e, modeCoeff f (mode e) (b e)) •
          treeLaw π t (fun e => modeChoice π f j₀ (mode e) (b e)) := by
  exact ATRSpan.tree_mode_expansion π f j₀ t mode

/-- Lemma 9, exact comb contraction. -/
theorem comb_law (π : κ → ℝ) (f : J → κ → ℝ) (j : J) (n : ℕ)
    (m : Shape.Leaf (comb (n+1)) → Option J)
    (hfirst : m (combFirst (n+1)) = some j) :
    treeLaw π (comb (n+1)) (fun e => modeKernel π f (combModes j (n+1) m e)) =
      (squareMoment π f j *
        combCoefficient π f j n (fun i => m (Sum.inr i))) • modeTensor π f m := by
  exact ATRSpan.comb_law π f j n m hfirst

/-- Lemma 9, all higher interactions. -/
theorem highInteraction_mem (π : κ → ℝ) (f : J → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f)
    (hq : ∀ j, squareMoment π f j ≠ 0)
    (hc : ∀ i j k, cubicMoment π f (some i) (some j) (some k) ≠ 0)
    (S : Finset ι) (hS : 3 ≤ S.card) (mode : S → J) :
    basisInteraction π f S mode ∈ phyloSpan π := by
  exact ATRSpan.highInteraction_mem π f hπ hs hm ho hq hc S hS mode

/-- Lemma 9, symmetric pair squares. -/
theorem pair_square_mem (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (i j : ι) (hij : i ≠ j) (u : κ → ℝ) (hu : ∑ a, u a = 0) :
    pairInteraction π i j u u ∈ phyloSpan π := by
  exact ATRSpan.pair_square_mem π hπ hs i j hij u hu

/-- Lemma 10, removal of all singular parameters. -/
theorem nonsingularPhyloSpan_eq [Fintype ι] [DecidableEq ι] (π : κ → ℝ) :
    nonsingularPhyloSpan (ι := ι) π = phyloSpan π := by
  exact ATRSpan.nonsingularPhyloSpan_eq π

/-- Theorem 11, varying-composition ATR linear span. -/
theorem mem_variableATRSpan_iff [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    p ∈ variableATRSpan ↔ VariableConstraints p := by
  exact ATRSpan.mem_variableATRSpan_iff hk p

/-- Theorem 11, signed affine hull. -/
theorem signedVariableATRMixture_iff [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    SignedVariableATRMixture p ↔ SBDSpan.mass p = 1 ∧ VariableConstraints p := by
  exact ATRSpan.signedVariableATRMixture_iff hk p

/-- Theorem 11, complete linear invariants. -/
theorem variable_linear_rule_complete [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ variableATRSet, L p = 0) ↔ (∀ p, VariableConstraints p → L p = 0) := by
  exact ATRSpan.variable_linear_rule_complete hk L

end ATRSpanChallenge
