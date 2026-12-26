import AnchorConsistency.Main

noncomputable section
open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace AnchorConsistencyChallenge
open AnchorConsistency
variable {S R K : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]

theorem marginal_nonnegative {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) (j : Fin n) : 0 ≤ matchMarginal p i j := by
  exact AnchorConsistency.marginal_nonnegative p i j

theorem marginal_row {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (i : Fin m) : ∑ j : Fin n, matchMarginal p i j ≤ 1 := by
  exact AnchorConsistency.marginal_row p i

theorem marginal_column {m n : ℕ} {A : Type*} [Fintype A]
    (p : PairPosterior m n A) (j : Fin n) : ∑ i : Fin m, matchMarginal p i j ≤ 1 := by
  exact AnchorConsistency.marginal_column p j

theorem consistency_valid (owner : R → S) (P : Matrix R R ℝ) (hP : ValidKernel owner P) :
    ValidKernel owner (consistency owner P) := by
  exact AnchorConsistency.consistency_valid owner P hP

theorem sampled_valid {k : ℕ} (hk : 0 < k) (owner : R → S)
    (P : Matrix R R ℝ) (hP : ValidKernel owner P) (z : Fin k → S) :
    ValidKernel owner (sampledKernel owner P z) := by
  exact AnchorConsistency.sampled_valid hk owner P hP z

theorem anchor_nonnegative (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (s : S) (a b : R) : 0 ≤ anchorProduct owner P s a b := by
  exact AnchorConsistency.anchor_nonnegative owner P hP s a b

theorem anchor_le_one (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (s : S) (a b : R) : anchorProduct owner P s a b ≤ 1 := by
  exact AnchorConsistency.anchor_le_one owner P hP s a b

theorem consistency_lipschitz (owner : R → S) (P Q : Matrix R R ℝ)
    (hP : ValidKernel owner P) (hQ : ValidKernel owner Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : EntryClose P Q ε) :
    EntryClose (consistency owner P) (consistency owner Q) (2 * ε) := by
  exact AnchorConsistency.consistency_lipschitz owner P Q hP hQ hε hclose

theorem iterate_lipschitz (owner : R → S) (P Q : Matrix R R ℝ)
    (hP : ValidKernel owner P) (hQ : ValidKernel owner Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : EntryClose P Q ε) (r : ℕ) :
    EntryClose (iterateConsistency owner r P) (iterateConsistency owner r Q) (2 ^ r * ε) := by
  exact AnchorConsistency.iterate_lipschitz owner P Q hP hQ hε hclose r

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
  exact AnchorConsistency.shared_anchor_concentration Z hZ hIndependent hUniform g hg hk hε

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
  exact AnchorConsistency.posterior_anchor_concentration owner P hP Z hZ hIndependent hUniform hk hε

theorem sampled_rounds_error {k : ℕ} (hk : 0 < k) (owner : R → S)
    (P : Matrix R R ℝ) (hP : ValidKernel owner P) (z : Fin k → S)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : EntryClose (sampledKernel owner P z) (consistency owner P) ε) (r : ℕ) :
    EntryClose (iterateConsistency owner r (sampledKernel owner P z))
      (iterateConsistency owner r (consistency owner P)) (2 ^ r * ε) := by
  exact AnchorConsistency.sampled_rounds_error hk owner P hP z hε hclose r

theorem anchor_gram {k : ℕ} (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (z : Fin k → S) (a b : R) :
    (anchorFeatures owner P z * anchorCore owner z * (anchorFeatures owner P z)ᵀ) a b =
      (∑ i : Fin k, anchorProduct owner P (z i) a b) / k := by
  exact AnchorConsistency.anchor_gram owner P hP z a b

theorem anchor_width {k : ℕ} (owner : R → S) (z : Fin k → S) :
    Fintype.card (AnchorColumn owner z) =
      ∑ i : Fin k, Fintype.card {r : R // owner r = z i} := by
  exact AnchorConsistency.anchor_width owner z

theorem anchor_width_bound {k L : ℕ} (owner : R → S) (z : Fin k → S)
    (hL : ∀ s : S, Fintype.card {r : R // owner r = s} ≤ L) :
    Fintype.card (AnchorColumn owner z) ≤ k * L := by
  exact AnchorConsistency.anchor_width_bound owner z hL

theorem initial_representation {k : ℕ} (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (z : Fin k → S) :
    represented (correctedDiagonal owner
      (anchorFeatures owner P z * anchorCore owner z * (anchorFeatures owner P z)ᵀ))
      (anchorFeatures owner P z) (anchorCore owner z) = sampledKernel owner P z := by
  exact AnchorConsistency.initial_representation owner P hP z

theorem compact_consistency (owner : R → S) (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ)
    (hblock : BlockDiagonal owner D) (hD : Dᵀ = D) :
    consistency owner (represented D U H) =
      represented (correctedDiagonal owner
        (nextFeatures D U * nextCore (S := S) U H * (nextFeatures D U)ᵀ))
        (nextFeatures D U) (nextCore (S := S) U H) := by
  exact AnchorConsistency.compact_consistency owner D U H hblock hD

theorem next_core_symmetric (U : Matrix R K ℝ) (H : Matrix K K ℝ) (hH : Hᵀ = H) :
    (nextCore (S := S) U H)ᵀ = nextCore (S := S) U H := by
  exact AnchorConsistency.next_core_symmetric (S := S) U H hH

theorem corrected_symmetric (owner : R → S) (A : Matrix R R ℝ) (hA : Aᵀ = A) :
    (correctedDiagonal owner A)ᵀ = correctedDiagonal owner A := by
  exact AnchorConsistency.corrected_symmetric owner A hA

theorem doubled_width : Fintype.card (K ⊕ K) = 2 * Fintype.card K := by
  exact AnchorConsistency.doubled_width (K := K)

theorem profile_bilinear (owner : R → S) (D : Matrix R R ℝ)
    (U : Matrix R K ℝ) (H : Matrix K K ℝ) (hD : BlockDiagonal owner D)
    (A B : Finset R) (hdisjoint : ∀ a ∈ A, ∀ b ∈ B, owner a ≠ owner b) :
    (∑ a ∈ A, ∑ b ∈ B, represented D U H a b) =
      bilinear H (featureSum U A) (featureSum U B) := by
  exact AnchorConsistency.profile_bilinear owner D U H hD A B hdisjoint

theorem alignment_score_error (P Q : Matrix R R ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hclose : EntryClose P Q η) (pairs : Finset (R × R))
    {B : ℕ} (hcard : pairs.card ≤ B) :
    |alignmentScore P pairs - alignmentScore Q pairs| ≤ (B : ℝ) * η := by
  exact AnchorConsistency.alignment_score_error P Q hη hclose pairs hcard

theorem alignment_optimizer_regret {A : Type*} (P Q : Matrix R R ℝ)
    (pairs : A → Finset (R × R)) {η : ℝ} (hη : 0 ≤ η) (hclose : EntryClose P Q η)
    {B : ℕ} (hcard : ∀ a, (pairs a).card ≤ B) (chosen : A)
    (hchosen : ∀ a, alignmentScore Q (pairs a) ≤ alignmentScore Q (pairs chosen)) (a : A) :
    alignmentScore P (pairs a) - alignmentScore P (pairs chosen) ≤ 2 * (B : ℝ) * η := by
  exact AnchorConsistency.alignment_optimizer_regret P Q pairs hη hclose hcard chosen hchosen a

theorem unique_optimizer_recovery {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (best chosen : A)
    (hchosen : ∀ a, approx a ≤ approx chosen)
    (hgap : ∀ a, a ≠ best → 2 * E < score best - score a) : chosen = best := by
  exact AnchorConsistency.unique_optimizer_recovery score approx herr best chosen hchosen hgap

theorem true_optimizer_is_safe {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best : A)
    (hbest : ∀ a, score a ≤ score best) : SafeCandidate approx chosen E best := by
  exact AnchorConsistency.true_optimizer_is_safe score approx herr chosen best hbest

theorem safe_candidate_regret {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best a : A)
    (hchosen : ∀ b, approx b ≤ approx chosen) (hsafe : SafeCandidate approx chosen E a) :
    score best - score a ≤ 4 * E := by
  exact AnchorConsistency.safe_candidate_regret score approx herr chosen best a hchosen hsafe

theorem safe_set_exact {A : Type*} (score approx : A → ℝ) {E : ℝ}
    (herr : ∀ a, |score a - approx a| ≤ E) (chosen best : A)
    (hchosen : ∀ a, approx a ≤ approx chosen) (hbest : ∀ a, score a ≤ score best)
    (hgap : ∀ a, score a < score best → 4 * E < score best - score a) (a : A) :
    SafeCandidate approx chosen E a ↔ score a = score best := by
  exact AnchorConsistency.safe_set_exact score approx herr chosen best hchosen hbest hgap a

theorem one_letter_realization (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    matchMarginal (oneLetterPosterior p hp) 0 0 = p := by
  exact AnchorConsistency.one_letter_realization p hp

theorem edge_valid (u v : S) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ValidKernel id (edgeKernel u v t) := by
  exact AnchorConsistency.edge_valid u v t ht

theorem exact_oracle_obstruction (queries : Finset (S × S)) (u v : S) (huv : u ≠ v)
    (hmiss : ∀ ab ∈ queries, ¬ ((ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u))) :
    (∀ ab ∈ queries, edgeKernel u v 0 ab.1 ab.2 = edgeKernel u v 1 ab.1 ab.2) ∧
      consistency id (edgeKernel u v 0) u v ≠ consistency id (edgeKernel u v 1) u v := by
  exact AnchorConsistency.exact_oracle_obstruction queries u v huv hmiss

theorem clique_valid (B : Finset S) : ValidKernel id (cliqueKernel B) := by
  exact AnchorConsistency.clique_valid B

theorem clique_unobserved (B : Finset S) (a b : S) (h : ¬ (a ∈ B ∧ b ∈ B)) :
    cliqueKernel B a b = (1 : Matrix S S ℝ) a b := by
  exact AnchorConsistency.clique_unobserved B a b h

theorem clique_consistency (B : Finset S) (u v : S) (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    consistency id (cliqueKernel B) u v = (B.card : ℝ) / Fintype.card S := by
  exact AnchorConsistency.clique_consistency B u v hu hv huv

theorem indistinguishable_error (q d : ℝ) (hd : 0 ≤ d) :
    d / 2 ≤ |q| ∨ d / 2 ≤ |q-d| := by
  exact AnchorConsistency.indistinguishable_error q d hd

end AnchorConsistencyChallenge
