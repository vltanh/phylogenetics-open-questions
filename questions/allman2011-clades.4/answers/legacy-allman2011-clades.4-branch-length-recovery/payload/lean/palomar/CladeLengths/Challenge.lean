import Mathlib

/-! Canonical finite-model definitions. The species topology is a star of
two-tip clades plus singleton anchors. It is not an arbitrary binary species
tree. Root survival is a counted first-step Kingman recursion. -/
namespace CladeLengths
open Finset
noncomputable section

def rootPairs (n : ℕ) : Finset (Fin (n + 3) × Fin (n + 3)) := univ.offDiag

def rootSafePairs (n : ℕ) : Finset (Fin (n + 3) × Fin (n + 3)) :=
  (univ.erase (0 : Fin (n + 3))).offDiag

def safeRatio (n : ℕ) : ℝ := (rootSafePairs n).card / (rootPairs n).card

/-- n+2 root lineages, one distinguished singleton. Survival means that it
avoids every merger until all other lineages have merged to one. -/
def rootSurvival : ℕ → ℝ
  | 0 => 1
  | n + 1 => safeRatio n * rootSurvival n

def splitCount {ι : Type*} [Fintype ι] (b : ι → Bool) : ℕ :=
  (univ.filter fun i => b i = true).card

abbrev StarTaxon (ι : Type*) (s : ℕ) := (ι × Bool) ⊕ Fin s

/-- Root lineage i has one block if its cherry merged below the root,
and two singleton blocks otherwise; anchors always contribute one each. -/
abbrev RootLineage {ι : Type*} (b : ι → Bool) (s : ℕ) :=
  (Σ i : ι, Fin (if b i then 2 else 1)) ⊕ Fin s

def cherryBlock {ι : Type*} [DecidableEq ι] (s : ℕ) (i : ι) : Finset (StarTaxon ι s) :=
  {Sum.inl (i, false), Sum.inl (i, true)}

def cladeCompatible {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def rootWeight {ι : Type*} [Fintype ι] (s : ℕ) (b : ι → Bool) : ℝ :=
  rootSurvival (Fintype.card ι + s + splitCount b - 2)

def bernoulli {ι : Type*} [Fintype ι] (x : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∏ i, if b i then x i else 1 - x i

def moment {ι : Type*} [Fintype ι] [DecidableEq ι] (p : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ b, if b i then p b else 0

def weightedNormalizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) (x : ι → ℝ) : ℝ := ∑ b, w b * bernoulli x b

def weightedMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (∑ b, if b i then w b * bernoulli x b else 0) / weightedNormalizer w x

/-- Raw complement-clade probability; x_i is the chance that cherry i
enters the root as two lineages. -/
def rawDeletion {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ b, if b i then rootWeight s b * bernoulli x b else 0

def subsetDeletion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (I : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ I, rawDeletion s x i

/-- Vertex value whose Bernoulli extension is the subset sum. -/
def subsetVertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (I : Finset ι) (b : ι → Bool) : ℝ :=
  ((I.filter fun i => b i = true).card : ℝ) * rootWeight s b

def kingmanWeight (k : ℝ) : ℝ := 2 / (k * (k - 1))

def recoveryConstant (r s : ℕ) : ℝ :=
  2 * (s : ℝ) / ((2 * (r : ℝ) + s) * (2 * (r : ℝ) + s - 1) *
    (2 * (r : ℝ) + s - 2))

def fillConfig {ι : Type*} [DecidableEq ι] (j : ι)
    (c : {i : ι // i ≠ j} → Bool) (v : Bool) : ι → Bool :=
  fun i => if h : i = j then v else c ⟨i, h⟩

def coordinateMix {ι : Type*} [DecidableEq ι] (S : Finset ι) (x y : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ S then x i else y i

def IncreasingSubsetSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ι → ℝ) (c : ℝ) : Prop :=
  ∀ (I : Finset ι) (j : ι) (z : ι → ℝ),
    (∀ k, 0 ≤ z k ∧ z k ≤ 1) →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → j ∈ I →
      c * (b - a) ≤
        (∑ i ∈ I, f (Function.update z j b) i) -
        (∑ i ∈ I, f (Function.update z j a) i)

def DecreasingComplementSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ (I : Finset ι) (j : ι) (z : ι → ℝ),
    (∀ k, 0 ≤ z k ∧ z k ≤ 1) →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → j ∉ I →
      (∑ i ∈ I, f (Function.update z j b) i) ≤
        (∑ i ∈ I, f (Function.update z j a) i)

end

end CladeLengths

namespace CladeLengthsChallenge
open CladeLengths Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma 1: counted safe-pair ratio. -/
theorem safe_ratio_formula (n : ℕ) : safeRatio n = (n + 1 : ℝ) / (n + 3 : ℝ) := by
  sorry

/-- Lemma 1: root survival recurrence solution. -/
theorem root_survival_formula (n : ℕ) :
    rootSurvival n = 2 / ((n + 2 : ℝ) * (n + 1 : ℝ)) := by
  sorry

/-- Lemma 1: positive root survival. -/
theorem root_survival_pos (n : ℕ) : 0 < rootSurvival n := by
  sorry

/-- Proposition 2: actual root lineage count. -/
theorem root_lineage_count {ι : Type*} [Fintype ι] (b : ι → Bool) (s : ℕ) :
    Fintype.card (RootLineage b s) = Fintype.card ι + s + splitCount b := by
  sorry

/-- Proposition 2: mixture weight. -/
theorem root_weight_formula {ι : Type*} [Fintype ι] (s : ℕ)
    (hbase : 2 ≤ Fintype.card ι + s) (b : ι → Bool) :
    rootWeight s b = 2 / ((Fintype.card ι + s + splitCount b : ℕ) : ℝ) /
      ((Fintype.card ι + s + splitCount b - 1 : ℕ) : ℝ) := by
  sorry

/-- Proposition 2: actual tip-set incompatibility. -/
theorem merged_cherry_blocks_deletion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (anchor : Fin s) (i : ι) :
    ¬cladeCompatible (cherryBlock s i)
      (univ.erase (Sum.inl (i, false) : StarTaxon ι s)) := by
  sorry

/-- Proposition 2: Bernoulli normalization. -/
theorem bernoulli_total (x : ι → ℝ) : (∑ b, bernoulli x b) = 1 := by
  sorry

/-- Proposition 2: Bernoulli nonnegativity. -/
theorem bernoulli_nonneg (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (b : ι → Bool) :
    0 ≤ bernoulli x b := by
  sorry

/-- Proposition 2: subset expectation identity. -/
theorem subset_deletion_expectation (s : ℕ) (I : Finset ι) (x : ι → ℝ) :
    subsetDeletion s I x = ∑ b, subsetVertex s I b * bernoulli x b := by
  sorry

/-- Lemma 3: rational root weight. -/
theorem root_weight_kingman (s : ℕ) (hbase : 2 ≤ Fintype.card ι + s) (b : ι → Bool) :
    rootWeight s b = kingmanWeight (Fintype.card ι + s + splitCount b) := by
  sorry

/-- Lemma 3: exact selected vertex difference. -/
theorem kingman_inside_slope (K a : ℝ) (hK : 2 ≤ K) :
    (a + 1) * kingmanWeight (K + 1) - a * kingmanWeight K =
      2 * (K - 1 - 2 * a) / ((K - 1) * K * (K + 1)) := by
  sorry

/-- Lemma 3: exact unselected vertex difference. -/
theorem kingman_outside_slope (K a : ℝ) (hK : 2 ≤ K) :
    a * kingmanWeight (K + 1) - a * kingmanWeight K =
      -4 * a / ((K - 1) * K * (K + 1)) := by
  sorry

/-- Lemma 3: positive recovery constant. -/
theorem recovery_constant_pos (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    0 < recoveryConstant r s := by
  sorry

/-- Lemma 3: uniform scalar lower bound. -/
theorem scalar_inside_lower_bound (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (K a : ℝ) (hK : 2 ≤ K) (hupper : K ≤ 2 * (r : ℝ) + s - 1)
    (hnum : (s : ℝ) ≤ K - 1 - 2 * a) :
    recoveryConstant r s ≤ (a + 1) * kingmanWeight (K + 1) - a * kingmanWeight K := by
  sorry

/-- Lemma 3: selected subset vertex bound. -/
theorem subset_vertex_inside (s : ℕ) (hs : 1 ≤ s) (I : Finset ι) (j : ι)
    (hj : j ∈ I) (b : ι → Bool) (hb : b j = false) :
    recoveryConstant (Fintype.card ι) s ≤
      subsetVertex s I (Function.update b j true) - subsetVertex s I b := by
  sorry

/-- Lemma 3: unselected subset vertex bound. -/
theorem subset_vertex_outside (s : ℕ) (hs : 1 ≤ s) (I : Finset ι) (j : ι)
    (hj : j ∉ I) (b : ι → Bool) (hb : b j = false) :
    subsetVertex s I (Function.update b j true) - subsetVertex s I b ≤ 0 := by
  sorry

/-- Lemma 4: finite coordinate telescope. -/
theorem finite_coordinate_comparison (F : (ι → ℝ) → ℝ) (x y d : ι → ℝ)
    (hstep : ∀ (S : Finset ι) (j : ι), j ∉ S →
      d j ≤ F (Function.update (coordinateMix S x y) j (x j)) -
        F (coordinateMix S x y)) :
    (∑ j, d j) ≤ F x - F y := by
  sorry

/-- Lemma 4: signed subset comparison. -/
theorem subset_coordinate_comparison (f : (ι → ℝ) → ι → ℝ) (c : ℝ)
    (hinc : IncreasingSubsetSlope f c) (hdec : DecreasingComplementSlope f)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (I : Finset ι)
    (hI : ∀ i ∈ I, y i ≤ x i) (hO : ∀ i ∉ I, x i ≤ y i) :
    c * (∑ i ∈ I, (x i - y i)) ≤
      (∑ i ∈ I, f x i) - (∑ i ∈ I, f y i) := by
  sorry

/-- Lemma 4: exact coordinate decomposition. -/
theorem bernoulli_extension_difference (f : (ι → Bool) → ℝ) (x : ι → ℝ)
    (j : ι) (a b : ℝ) :
    (∑ z, f z * bernoulli (Function.update x j b) z) -
      (∑ z, f z * bernoulli (Function.update x j a) z) =
      (b - a) * ∑ c : {i : ι // i ≠ j} → Bool,
        (f (fillConfig j c true) - f (fillConfig j c false)) *
          bernoulli (fun i : {i : ι // i ≠ j} => x i) c := by
  sorry

/-- Lemma 4: selected coordinate lower bound. -/
theorem subset_coordinate_increase (s : ℕ) (hs : 1 ≤ s) (I : Finset ι)
    (j : ι) (hj : j ∈ I) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (a b : ℝ) (hab : a ≤ b) :
    recoveryConstant (Fintype.card ι) s * (b - a) ≤
      subsetDeletion s I (Function.update x j b) - subsetDeletion s I (Function.update x j a) := by
  sorry

/-- Lemma 4: unselected coordinate monotonicity. -/
theorem subset_coordinate_decrease (s : ℕ) (hs : 1 ≤ s) (I : Finset ι)
    (j : ι) (hj : j ∉ I) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (a b : ℝ) (hab : a ≤ b) :
    subsetDeletion s I (Function.update x j b) ≤ subsetDeletion s I (Function.update x j a) := by
  sorry

/-- Theorem 5: generic finite sign partition. -/
theorem subset_slopes_l1_inverse (f : (ι → ℝ) → ι → ℝ) (c : ℝ)
    (hinc : IncreasingSubsetSlope f c) (hdec : DecreasingComplementSlope f)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    c * (∑ i, |x i - y i|) ≤ ∑ i, |f x i - f y i| := by
  sorry

/-- Theorem 5: concrete global inverse bound. -/
theorem raw_deletion_l1_inverse (s : ℕ) (hs : 1 ≤ s) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    recoveryConstant (Fintype.card ι) s * (∑ i, |x i - y i|) ≤
      ∑ i, |rawDeletion s x i - rawDeletion s y i| := by
  sorry

/-- Theorem 5: closed-cube injectivity. -/
theorem raw_deletion_injective (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (heq : rawDeletion s x = rawDeletion s y) : x = y := by
  sorry

/-- Theorem 5: actual positive coalescent lengths. -/
theorem raw_positive_lengths_identified (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (t u : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (heq : rawDeletion s (fun i => Real.exp (-t i)) =
      rawDeletion s (fun i => Real.exp (-u i))) : t = u := by
  sorry

/-- Corollary 6: residual certificate. -/
theorem raw_residual_certificate (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    (∑ i, |x i - y i|) ≤
      (∑ i, |rawDeletion s x i - rawDeletion s y i|) /
        recoveryConstant (Fintype.card ι) s := by
  sorry

/-- Proposition 7: actual Bernoulli marginal. -/
theorem bernoulli_moment (x : ι → ℝ) (i : ι) : moment (bernoulli x) i = x i := by
  sorry

/-- Proposition 7: positive reweighting preserves zero mass. -/
theorem positive_reweighting_zero_iff {β : Type*} [Fintype β]
    (w p : β → ℝ) (hw : ∀ b, 0 < w b) (hp : ∀ b, 0 ≤ p b) :
    (∑ b, w b * p b) = 0 ↔ (∑ b, p b) = 0 := by
  sorry

/-- Proposition 7: weighted normalization is positive. -/
theorem weighted_normalizer_pos (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 0 < weightedNormalizer w x := by
  sorry

/-- Proposition 7: zero endpoint. -/
theorem weighted_mean_zero_iff (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) :
    weightedMean w x i = 0 ↔ x i = 0 := by
  sorry

/-- Proposition 7: one endpoint. -/
theorem weighted_mean_one_iff (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) :
    weightedMean w x i = 1 ↔ x i = 1 := by
  sorry

end

end CladeLengthsChallenge
