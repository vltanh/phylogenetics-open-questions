import Mathlib

/-! Independent Palomar challenge: this file imports no local development.
Its named placeholders are the kernel comparison targets. The proofs are in
Solution and the modules it imports. -/
noncomputable section
open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace AnchorConsistency

-- BEGIN INDEPENDENT DEFINITIONS
section

variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def fiberIndicator (owner : R → S) (s : S) (r : R) : ℝ :=
  if owner r = s then 1 else 0

def fiberSum (owner : R → S) (s : S) (f : R → ℝ) : ℝ :=
  ∑ r : R, fiberIndicator owner s r * f r

def resetIdentity (owner : R → S) (A : Matrix R R ℝ) : Matrix R R ℝ :=
  fun a b => if owner a = owner b then if a = b then 1 else 0 else A a b

def blockPart (owner : R → S) (A : Matrix R R ℝ) : Matrix R R ℝ :=
  fun a b => if owner a = owner b then A a b else 0

def BlockDiagonal (owner : R → S) (A : Matrix R R ℝ) : Prop :=
  ∀ a b, owner a ≠ owner b → A a b = 0

structure ValidKernel (owner : R → S) (P : Matrix R R ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ P a b
  symmetric : ∀ a b, P a b = P b a
  self : ∀ a b, owner a = owner b → P a b = if a = b then 1 else 0
  row : ∀ a s, fiberSum owner s (P a) ≤ 1

def anchorProduct (owner : R → S) (P : Matrix R R ℝ) (s : S) (a b : R) : ℝ :=
  ∑ r : R, fiberIndicator owner s r * P a r * P r b

def sampledKernel {k : ℕ} (owner : R → S) (P : Matrix R R ℝ) (z : Fin k → S) : Matrix R R ℝ :=
  resetIdentity owner (fun a b => (∑ i : Fin k, anchorProduct owner P (z i) a b) / k)

def consistency (owner : R → S) (P : Matrix R R ℝ) : Matrix R R ℝ :=
  resetIdentity owner (fun a b => (∑ s : S, anchorProduct owner P s a b) / Fintype.card S)

def EntryClose (P Q : Matrix R R ℝ) (ε : ℝ) : Prop :=
  ∀ a b, |P a b - Q a b| ≤ ε

def iterateConsistency (owner : R → S) : ℕ → Matrix R R ℝ → Matrix R R ℝ
  | 0, P => P
  | n+1, P => consistency owner (iterateConsistency owner n P)

def alignmentScore (P : Matrix R R ℝ) (pairs : Finset (R × R)) : ℝ :=
  ∑ p ∈ pairs, P p.1 p.2

end

section

structure PairAlignment (m n : ℕ) where
  matchedPairs : Finset (Fin m × Fin n)
  row_unique : ∀ {i j j'}, (i,j) ∈ matchedPairs → (i,j') ∈ matchedPairs → j = j'
  col_unique : ∀ {i i' j}, (i,j) ∈ matchedPairs → (i',j) ∈ matchedPairs → i = i'
  increasing : ∀ {i i' j j'}, (i,j) ∈ matchedPairs → (i',j') ∈ matchedPairs → i < i' → j < j'

structure PairPosterior (m n : ℕ) (A : Type*) [Fintype A] where
  alignment : A → PairAlignment m n
  probability : A → ℝ
  nonneg : ∀ a, 0 ≤ probability a
  total : ∑ a, probability a = 1

 def matchMarginal {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) (j : Fin n) : ℝ :=
  ∑ a : A, p.probability a * if (i,j) ∈ (p.alignment a).matchedPairs then 1 else 0

def normalizePosterior {m n : ℕ} {A : Type*} [Fintype A]
    (alignment : A → PairAlignment m n) (weight : A → ℝ)
    (hw : ∀ a, 0 ≤ weight a) (hZ : 0 < ∑ a, weight a) : PairPosterior m n A where
  alignment := alignment
  probability a := weight a / ∑ b, weight b
  nonneg a := div_nonneg (hw a) hZ.le
  total := by rw [← Finset.sum_div, div_self hZ.ne']

end

section

def empiricalMean {Ω S : Type*} {k : ℕ}
    (Z : Fin k → Ω → S) (g : S → ℝ) (ω : Ω) : ℝ :=
  (∑ i, g (Z i ω)) / k

def populationMean {S : Type*} [Fintype S] (g : S → ℝ) : ℝ :=
  (∑ s, g s) / Fintype.card S

def UniformExpectations {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    {k : ℕ} (Z : Fin k → Ω → S) (μ : Measure Ω) : Prop :=
  ∀ (i : Fin k) (f : S → ℝ),
    (∫ ω, f (Z i ω) ∂μ) = populationMean f

end

section

variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R]

end

section

variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R]

end

section

variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R]

abbrev AnchorColumn {k : ℕ} (owner : R → S) (z : Fin k → S) :=
  Σ i : Fin k, {r : R // owner r = z i}

def anchorFeatures {k : ℕ} (owner : R → S) (P : Matrix R R ℝ) (z : Fin k → S) :
    Matrix R (AnchorColumn owner z) ℝ := fun a ir => P a ir.2.1

def anchorCore {k : ℕ} (owner : R → S) (z : Fin k → S) :
    Matrix (AnchorColumn owner z) (AnchorColumn owner z) ℝ := (k : ℝ)⁻¹ • 1

def represented {K : Type*} [Fintype K] (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ) : Matrix R R ℝ := D + U * H * Uᵀ

def correctedDiagonal (owner : R → S) (A : Matrix R R ℝ) : Matrix R R ℝ :=
  1 - blockPart owner A

variable {K : Type*} [Fintype K] [DecidableEq K]

def nextFeatures (D : Matrix R R ℝ) (U : Matrix R K ℝ) : Matrix R (K ⊕ K) ℝ :=
  Matrix.fromCols U (D * U)

def nextCore (U : Matrix R K ℝ) (H : Matrix K K ℝ) : Matrix (K ⊕ K) (K ⊕ K) ℝ :=
  (Fintype.card S : ℝ)⁻¹ • Matrix.fromBlocks (H * (Uᵀ * U) * H) H H 0

def featureSum (U : Matrix R K ℝ) (A : Finset R) : K → ℝ := fun i => ∑ a ∈ A, U a i

def bilinear (H : Matrix K K ℝ) (x y : K → ℝ) : ℝ := ∑ i : K, ∑ j : K, x i * H i j * y j

end

section

variable {R : Type*} [Fintype R] [DecidableEq R]

def SafeCandidate {A : Type*} (approx : A → ℝ) (chosen : A) (E : ℝ) (a : A) : Prop :=
  approx chosen - approx a ≤ 2 * E

end

section

def oneLetterMatching (matched : Bool) : PairAlignment 1 1 where
  matchedPairs := if matched then {(0,0)} else ∅
  row_unique := by intro i j j' h h'; exact Subsingleton.elim _ _
  col_unique := by intro i i' j h h'; exact Subsingleton.elim _ _
  increasing := by
    intro i i' j j' h h' hlt
    have heq : i = i' := Subsingleton.elim _ _
    exact False.elim ((ne_of_lt hlt) heq)

def oneLetterPosterior (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PairPosterior 1 1 Bool where
  alignment := oneLetterMatching
  probability := fun b => if b then p else 1-p
  nonneg := by
    intro b
    cases b
    · change 0 ≤ 1-p
      linarith [hp.2]
    · exact hp.1
  total := by
    rw [Fintype.sum_bool]
    change p + (1-p) = 1
    ring

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def edgeKernel (u v : S) (t : ℝ) : Matrix S S ℝ := fun a b =>
  if a = b then 1 else if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then t else 0

def cliqueKernel (B : Finset S) : Matrix S S ℝ := fun a b =>
  if a = b ∨ (a ∈ B ∧ b ∈ B) then 1 else 0

end
-- END INDEPENDENT DEFINITIONS
end AnchorConsistency

namespace AnchorConsistencyChallenge
open AnchorConsistency
variable {S R K : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]

theorem marginal_nonnegative {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) (j : Fin n) : 0 ≤ matchMarginal p i j := by
  sorry

theorem marginal_row {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) : ∑ j : Fin n, matchMarginal p i j ≤ 1 := by
  sorry

theorem marginal_column {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (j : Fin n) : ∑ i : Fin m, matchMarginal p i j ≤ 1 := by
  sorry

theorem consistency_valid (owner : R → S) (P : Matrix R R ℝ) (hP : ValidKernel owner P) :
    ValidKernel owner (consistency owner P) := by
  sorry

theorem sampled_valid {k : ℕ} (hk : 0 < k) (owner : R → S)
    (P : Matrix R R ℝ) (hP : ValidKernel owner P) (z : Fin k → S) :
    ValidKernel owner (sampledKernel owner P z) := by
  sorry

theorem anchor_nonnegative (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (s : S) (a b : R) : 0 ≤ anchorProduct owner P s a b := by
  sorry

theorem anchor_le_one (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (s : S) (a b : R) : anchorProduct owner P s a b ≤ 1 := by
  sorry

theorem consistency_lipschitz (owner : R → S) (P Q : Matrix R R ℝ)
    (hP : ValidKernel owner P) (hQ : ValidKernel owner Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : EntryClose P Q ε) :
    EntryClose (consistency owner P) (consistency owner Q) (2 * ε) := by
  sorry

theorem iterate_lipschitz (owner : R → S) (P Q : Matrix R R ℝ)
    (hP : ValidKernel owner P) (hQ : ValidKernel owner Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : EntryClose P Q ε) (r : ℕ) :
    EntryClose (iterateConsistency owner r P) (iterateConsistency owner r Q) (2 ^ r * ε) := by
  sorry

theorem shared_anchor_concentration
    {Ω S J : Type*} [MeasurableSpace Ω] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (Z : Fin k → Ω → S) (hZ : ∀ i, Measurable (Z i))
    (hIndependent : iIndepFun Z μ) (hUniform : UniformExpectations Z μ)
    (g : J → S → ℝ) (hg : ∀ j s, g j s ∈ Set.Icc (0 : ℝ) 1)
    (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ j, ε ≤ |empiricalMean Z (g j) ω - populationMean (g j)|} ≤
      2 * (Fintype.card J : ℝ) * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  sorry

theorem posterior_anchor_concentration
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    (owner : R → S) (P : Matrix R R ℝ) (hP : ValidKernel owner P)
    (Z : Fin k → Ω → S) (hZ : ∀ i, Measurable (Z i))
    (hIndependent : iIndepFun Z μ) (hUniform : UniformExpectations Z μ)
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ a b, ε ≤
      |sampledKernel owner P (fun i => Z i ω) a b - consistency owner P a b|} ≤
      2 * ((Fintype.card R : ℝ) ^ 2) * Real.exp (-2 * (k : ℝ) * ε ^ 2) := by
  sorry

theorem sampled_rounds_error {k : ℕ} (hk : 0 < k) (owner : R → S)
    (P : Matrix R R ℝ) (hP : ValidKernel owner P) (z : Fin k → S)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : EntryClose (sampledKernel owner P z) (consistency owner P) ε) (r : ℕ) :
    EntryClose (iterateConsistency owner r (sampledKernel owner P z))
      (iterateConsistency owner r (consistency owner P)) (2 ^ r * ε) := by
  sorry

theorem anchor_gram {k : ℕ} (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (z : Fin k → S) (a b : R) :
    (anchorFeatures owner P z * anchorCore owner z * (anchorFeatures owner P z)ᵀ) a b =
      (∑ i : Fin k, anchorProduct owner P (z i) a b) / k := by
  sorry

theorem anchor_width {k : ℕ} (owner : R → S) (z : Fin k → S) :
    Fintype.card (AnchorColumn owner z) =
      ∑ i : Fin k, Fintype.card {r : R // owner r = z i} := by
  sorry

theorem anchor_width_bound {k L : ℕ} (owner : R → S) (z : Fin k → S)
    (hL : ∀ s : S, Fintype.card {r : R // owner r = s} ≤ L) :
    Fintype.card (AnchorColumn owner z) ≤ k * L := by
  sorry

theorem initial_representation {k : ℕ} (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (z : Fin k → S) :
    represented (correctedDiagonal owner
      (anchorFeatures owner P z * anchorCore owner z * (anchorFeatures owner P z)ᵀ))
      (anchorFeatures owner P z) (anchorCore owner z) = sampledKernel owner P z := by
  sorry

theorem compact_consistency (owner : R → S) (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ)
    (hblock : BlockDiagonal owner D) (hD : Dᵀ = D) :
    consistency owner (represented D U H) =
      represented (correctedDiagonal owner
        (nextFeatures D U * nextCore (S := S) U H * (nextFeatures D U)ᵀ))
        (nextFeatures D U) (nextCore (S := S) U H) := by
  sorry

theorem next_core_symmetric (U : Matrix R K ℝ) (H : Matrix K K ℝ) (hH : Hᵀ = H) :
    (nextCore (S := S) U H)ᵀ = nextCore (S := S) U H := by
  sorry

theorem corrected_symmetric (owner : R → S) (A : Matrix R R ℝ) (hA : Aᵀ = A) :
    (correctedDiagonal owner A)ᵀ = correctedDiagonal owner A := by
  sorry

theorem doubled_width : Fintype.card (K ⊕ K) = 2 * Fintype.card K := by
  sorry

theorem profile_bilinear (owner : R → S) (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ) (hD : BlockDiagonal owner D)
    (A B : Finset R) (hdisjoint : ∀ a ∈ A, ∀ b ∈ B, owner a ≠ owner b) :
    (∑ a ∈ A, ∑ b ∈ B, represented D U H a b) =
      bilinear H (featureSum U A) (featureSum U B) := by
  sorry

theorem alignment_score_error (P Q : Matrix R R ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hclose : EntryClose P Q η) (pairs : Finset (R × R))
    {B : ℕ} (hcard : pairs.card ≤ B) :
    |alignmentScore P pairs - alignmentScore Q pairs| ≤ (B : ℝ) * η := by
  sorry

theorem alignment_optimizer_regret {A : Type*} (P Q : Matrix R R ℝ)
    (pairs : A → Finset (R × R)) {η : ℝ} (hη : 0 ≤ η) (hclose : EntryClose P Q η)
    {B : ℕ} (hcard : ∀ a, (pairs a).card ≤ B) (chosen : A)
    (hchosen : ∀ a, alignmentScore Q (pairs a) ≤ alignmentScore Q (pairs chosen)) (a : A) :
    alignmentScore P (pairs a) - alignmentScore P (pairs chosen) ≤ 2 * (B : ℝ) * η := by
  sorry

theorem unique_optimizer_recovery {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (best chosen : A)
    (hchosen : ∀ a, approx a ≤ approx chosen)
    (hgap : ∀ a, a ≠ best → 2 * E < score best - score a) : chosen = best := by
  sorry

theorem true_optimizer_is_safe {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best : A)
    (hbest : ∀ a, score a ≤ score best) : SafeCandidate approx chosen E best := by
  sorry

theorem safe_candidate_regret {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best a : A)
    (hchosen : ∀ b, approx b ≤ approx chosen) (hsafe : SafeCandidate approx chosen E a) :
    score best - score a ≤ 4 * E := by
  sorry

theorem safe_set_exact {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best : A)
    (hchosen : ∀ a, approx a ≤ approx chosen) (hbest : ∀ a, score a ≤ score best)
    (hgap : ∀ a, score a < score best → 4 * E < score best - score a) (a : A) :
    SafeCandidate approx chosen E a ↔ score a = score best := by
  sorry

theorem one_letter_realization (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    matchMarginal (oneLetterPosterior p hp) 0 0 = p := by
  sorry

theorem edge_valid (u v : S) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ValidKernel id (edgeKernel u v t) := by
  sorry

theorem exact_oracle_obstruction (queries : Finset (S × S)) (u v : S) (huv : u ≠ v)
    (hmiss : ∀ ab ∈ queries, ¬ ((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u))) :
    (∀ ab ∈ queries, edgeKernel u v 0 ab.1 ab.2 = edgeKernel u v 1 ab.1 ab.2) ∧
      consistency id (edgeKernel u v 0) u v ≠ consistency id (edgeKernel u v 1) u v := by
  sorry

theorem clique_valid (B : Finset S) : ValidKernel id (cliqueKernel B) := by
  sorry

theorem clique_unobserved (B : Finset S) (a b : S) (h : ¬ (a ∈ B ∧ b ∈ B)) :
    cliqueKernel B a b = (1 : Matrix S S ℝ) a b := by
  sorry

theorem clique_consistency (B : Finset S) (u v : S) (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    consistency id (cliqueKernel B) u v = (B.card : ℝ) / Fintype.card S := by
  sorry

theorem indistinguishable_error (q d : ℝ) (hd : 0 ≤ d) :
    d / 2 ≤ |q| ∨ d / 2 ≤ |q-d| := by
  sorry

end AnchorConsistencyChallenge
