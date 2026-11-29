import CladeLengths.Main

/-! Canonical finite-model definitions. The species topology is a star of
two-tip clades plus singleton anchors. It is not an arbitrary binary species
tree. Root survival is a counted first-step Kingman recursion. -/
namespace CladeLengthsChallenge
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

def moment {ι : Type*} [Fintype ι] (p : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ b, if b i then p b else 0

def weightedNormalizer {ι : Type*} [Fintype ι]
    (w : (ι → Bool) → ℝ) (x : ι → ℝ) : ℝ := ∑ b, w b * bernoulli x b

def weightedMean {ι : Type*} [Fintype ι]
    (w : (ι → Bool) → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (∑ b, if b i then w b * bernoulli x b else 0) / weightedNormalizer w x

/-- Raw complement-clade probability; x_i is the chance that cherry i
enters the root as two lineages. -/
def rawDeletion {ι : Type*} [Fintype ι] (s : ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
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


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma 1: counted safe-pair ratio; source-reviewed, uncompiled. -/
theorem safe_ratio_formula (n : ℕ) : safeRatio n = (n + 1 : ℝ) / (n + 3 : ℝ) := by
  exact CladeLengths.safe_ratio_formula n

/-- Lemma 1: root survival recurrence solution; source-reviewed, uncompiled. -/
theorem root_survival_formula (n : ℕ) :
    rootSurvival n = 2 / ((n + 2 : ℝ) * (n + 1 : ℝ)) := by
  exact CladeLengths.root_survival_formula n

/-- Lemma 1: positive root survival; source-reviewed, uncompiled. -/
theorem root_survival_pos (n : ℕ) : 0 < rootSurvival n := by
  exact CladeLengths.root_survival_pos n

/-- Proposition 2: actual root lineage count; source-reviewed, uncompiled. -/
theorem root_lineage_count {ι : Type*} [Fintype ι] (b : ι → Bool) (s : ℕ) :
    Fintype.card (RootLineage b s) = Fintype.card ι + s + splitCount b := by
  exact CladeLengths.root_lineage_count b s

/-- Proposition 2: mixture weight; source-reviewed, uncompiled. -/
theorem root_weight_formula {ι : Type*} [Fintype ι] (s : ℕ)
    (hbase : 2 ≤ Fintype.card ι + s) (b : ι → Bool) :
    rootWeight s b = 2 / ((Fintype.card ι + s + splitCount b : ℕ) : ℝ) /
      ((Fintype.card ι + s + splitCount b - 1 : ℕ) : ℝ) := by
  exact CladeLengths.root_weight_formula s hbase b

/-- Proposition 2: actual tip-set incompatibility; source-reviewed, uncompiled. -/
theorem merged_cherry_blocks_deletion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (anchor : Fin s) (i : ι) :
    ¬cladeCompatible (cherryBlock s i)
      (univ.erase (Sum.inl (i, false) : StarTaxon ι s)) := by
  exact CladeLengths.merged_cherry_blocks_deletion s anchor i

/-- Proposition 2: Bernoulli normalization; source-reviewed, uncompiled. -/
theorem bernoulli_total (x : ι → ℝ) : (∑ b, bernoulli x b) = 1 := by
  exact CladeLengths.bernoulli_total x

/-- Proposition 2: Bernoulli nonnegativity; source-reviewed, uncompiled. -/
theorem bernoulli_nonneg (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (b : ι → Bool) :
    0 ≤ bernoulli x b := by
  exact CladeLengths.bernoulli_nonneg x hx b

/-- Proposition 2: subset expectation identity; source-reviewed, uncompiled. -/
theorem subset_deletion_expectation (s : ℕ) (I : Finset ι) (x : ι → ℝ) :
    subsetDeletion s I x = ∑ b, subsetVertex s I b * bernoulli x b := by
  exact CladeLengths.subset_deletion_expectation s I x

/-- Lemma 3: rational root weight; source-reviewed, uncompiled. -/
theorem root_weight_kingman (s : ℕ) (hbase : 2 ≤ Fintype.card ι + s) (b : ι → Bool) :
    rootWeight s b = kingmanWeight (Fintype.card ι + s + splitCount b) := by
  exact CladeLengths.root_weight_kingman s hbase b

/-- Lemma 3: exact selected vertex difference; source-reviewed, uncompiled. -/
theorem kingman_inside_slope (K a : ℝ) (hK : 2 ≤ K) :
    (a + 1) * kingmanWeight (K + 1) - a * kingmanWeight K =
      2 * (K - 1 - 2 * a) / ((K - 1) * K * (K + 1)) := by
  exact CladeLengths.kingman_inside_slope K a hK

/-- Lemma 3: exact unselected vertex difference; source-reviewed, uncompiled. -/
theorem kingman_outside_slope (K a : ℝ) (hK : 2 ≤ K) :
    a * kingmanWeight (K + 1) - a * kingmanWeight K =
      -4 * a / ((K - 1) * K * (K + 1)) := by
  exact CladeLengths.kingman_outside_slope K a hK

/-- Lemma 3: positive recovery constant; source-reviewed, uncompiled. -/
theorem recovery_constant_pos (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    0 < recoveryConstant r s := by
  exact CladeLengths.recovery_constant_pos r s hr hs

/-- Lemma 3: uniform scalar lower bound; source-reviewed, uncompiled. -/
theorem scalar_inside_lower_bound (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (K a : ℝ) (hK : 2 ≤ K) (hupper : K ≤ 2 * (r : ℝ) + s - 1)
    (hnum : (s : ℝ) ≤ K - 1 - 2 * a) :
    recoveryConstant r s ≤ (a + 1) * kingmanWeight (K + 1) - a * kingmanWeight K := by
  exact CladeLengths.scalar_inside_lower_bound r s hr hs K a hK hupper hnum

/-- Lemma 3: selected subset vertex bound; source-reviewed, uncompiled. -/
theorem subset_vertex_inside (s : ℕ) (hs : 1 ≤ s) (I : Finset ι) (j : ι)
    (hj : j ∈ I) (b : ι → Bool) (hb : b j = false) :
    recoveryConstant (Fintype.card ι) s ≤
      subsetVertex s I (Function.update b j true) - subsetVertex s I b := by
  exact CladeLengths.subset_vertex_inside s hs I j hj b hb

/-- Lemma 3: unselected subset vertex bound; source-reviewed, uncompiled. -/
theorem subset_vertex_outside (s : ℕ) (hs : 1 ≤ s) (I : Finset ι) (j : ι)
    (hj : j ∉ I) (b : ι → Bool) (hb : b j = false) :
    subsetVertex s I (Function.update b j true) - subsetVertex s I b ≤ 0 := by
  exact CladeLengths.subset_vertex_outside s hs I j hj b hb

/-- Lemma 4: finite coordinate telescope; source-reviewed, uncompiled. -/
theorem finite_coordinate_comparison (F : (ι → ℝ) → ℝ) (x y d : ι → ℝ)
    (hstep : ∀ (S : Finset ι) (j : ι), j ∉ S →
      d j ≤ F (Function.update (coordinateMix S x y) j (x j)) -
        F (coordinateMix S x y)) :
    (∑ j, d j) ≤ F x - F y := by
  exact CladeLengths.finite_coordinate_comparison F x y d hstep

/-- Lemma 4: signed subset comparison; source-reviewed, uncompiled. -/
theorem subset_coordinate_comparison (f : (ι → ℝ) → ι → ℝ) (c : ℝ)
    (hinc : IncreasingSubsetSlope f c) (hdec : DecreasingComplementSlope f)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (I : Finset ι)
    (hI : ∀ i ∈ I, y i ≤ x i) (hO : ∀ i ∉ I, x i ≤ y i) :
    c * (∑ i ∈ I, x i - y i) ≤
      (∑ i ∈ I, f x i) - (∑ i ∈ I, f y i) := by
  exact CladeLengths.subset_coordinate_comparison f c hinc hdec x y hx hy I hI hO

/-- Lemma 4: exact coordinate decomposition; source-reviewed, uncompiled. -/
theorem bernoulli_extension_difference (f : (ι → Bool) → ℝ) (x : ι → ℝ)
    (j : ι) (a b : ℝ) :
    (∑ z, f z * bernoulli (Function.update x j b) z) -
      (∑ z, f z * bernoulli (Function.update x j a) z) =
      (b - a) * ∑ c : {i : ι // i ≠ j} → Bool,
        (f (fillConfig j c true) - f (fillConfig j c false)) *
          bernoulli (fun i : {i : ι // i ≠ j} => x i) c := by
  exact CladeLengths.bernoulli_extension_difference f x j a b

/-- Lemma 4: selected coordinate lower bound; source-reviewed, uncompiled. -/
theorem subset_coordinate_increase (s : ℕ) (hs : 1 ≤ s) (I : Finset ι)
    (j : ι) (hj : j ∈ I) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (a b : ℝ) (hab : a ≤ b) :
    recoveryConstant (Fintype.card ι) s * (b - a) ≤
      subsetDeletion s I (Function.update x j b) - subsetDeletion s I (Function.update x j a) := by
  exact CladeLengths.subset_coordinate_increase s hs I j hj x hx a b hab

/-- Lemma 4: unselected coordinate monotonicity; source-reviewed, uncompiled. -/
theorem subset_coordinate_decrease (s : ℕ) (hs : 1 ≤ s) (I : Finset ι)
    (j : ι) (hj : j ∉ I) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (a b : ℝ) (hab : a ≤ b) :
    subsetDeletion s I (Function.update x j b) ≤ subsetDeletion s I (Function.update x j a) := by
  exact CladeLengths.subset_coordinate_decrease s hs I j hj x hx a b hab

/-- Theorem 5: generic finite sign partition; source-reviewed, uncompiled. -/
theorem subset_slopes_l1_inverse (f : (ι → ℝ) → ι → ℝ) (c : ℝ)
    (hinc : IncreasingSubsetSlope f c) (hdec : DecreasingComplementSlope f)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    c * (∑ i, |x i - y i|) ≤ ∑ i, |f x i - f y i| := by
  exact CladeLengths.subset_slopes_l1_inverse f c hinc hdec x y hx hy

/-- Theorem 5: concrete global inverse bound; source-reviewed, uncompiled. -/
theorem raw_deletion_l1_inverse (s : ℕ) (hs : 1 ≤ s) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    recoveryConstant (Fintype.card ι) s * (∑ i, |x i - y i|) ≤
      ∑ i, |rawDeletion s x i - rawDeletion s y i| := by
  exact CladeLengths.raw_deletion_l1_inverse s hs x y hx hy

/-- Theorem 5: closed-cube injectivity; source-reviewed, uncompiled. -/
theorem raw_deletion_injective (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (heq : rawDeletion s x = rawDeletion s y) : x = y := by
  exact CladeLengths.raw_deletion_injective s hs hr x y hx hy heq

/-- Theorem 5: actual positive coalescent lengths; source-reviewed, uncompiled. -/
theorem raw_positive_lengths_identified (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (t u : ι → ℝ)
    (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (heq : rawDeletion s (fun i => Real.exp (-t i)) =
      rawDeletion s (fun i => Real.exp (-u i))) : t = u := by
  exact CladeLengths.raw_positive_lengths_identified s hs hr t u ht hu heq

/-- Corollary 6: residual certificate; source-reviewed, uncompiled. -/
theorem raw_residual_certificate (s : ℕ) (hs : 1 ≤ s)
    (hr : 1 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    (∑ i, |x i - y i|) ≤
      (∑ i, |rawDeletion s x i - rawDeletion s y i|) /
        recoveryConstant (Fintype.card ι) s := by
  exact CladeLengths.raw_residual_certificate s hs hr x y hx hy

/-- Proposition 7: actual Bernoulli marginal; source-reviewed, uncompiled. -/
theorem bernoulli_moment (x : ι → ℝ) (i : ι) : moment (bernoulli x) i = x i := by
  exact CladeLengths.bernoulli_moment x i

/-- Proposition 7: positive reweighting preserves zero mass; source-reviewed, uncompiled. -/
theorem positive_reweighting_zero_iff {β : Type*} [Fintype β]
    (w p : β → ℝ) (hw : ∀ b, 0 < w b) (hp : ∀ b, 0 ≤ p b) :
    (∑ b, w b * p b) = 0 ↔ (∑ b, p b) = 0 := by
  exact CladeLengths.positive_reweighting_zero_iff w p hw hp

/-- Proposition 7: weighted normalization is positive; source-reviewed, uncompiled. -/
theorem weighted_normalizer_pos (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 0 < weightedNormalizer w x := by
  exact CladeLengths.weighted_normalizer_pos w hw x hx

/-- Proposition 7: zero endpoint; source-reviewed, uncompiled. -/
theorem weighted_mean_zero_iff (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) :
    weightedMean w x i = 0 ↔ x i = 0 := by
  exact CladeLengths.weighted_mean_zero_iff w hw x hx i

/-- Proposition 7: one endpoint; source-reviewed, uncompiled. -/
theorem weighted_mean_one_iff (w : (ι → Bool) → ℝ) (hw : ∀ b, 0 < w b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) :
    weightedMean w x i = 1 ↔ x i = 1 := by
  exact CladeLengths.weighted_mean_one_iff w hw x hx i

end CladeLengthsChallenge
