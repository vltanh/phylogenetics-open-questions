import Mathlib

/- Source module: QuintetRank.Defs -/
/-!
Exact finite formulas for the JC69/MSC witness. The stochastic interpretation
of the charged first-event recurrence is explained in the paper. No rank or
matrix certificate is assumed in these definitions.
-/

namespace QuintetRankChallenge

abbrev Charge := Fin 4
abbrev Pair := Charge × Charge
abbrev Triple := Charge × Charge × Charge
abbrev BlockIndex := Fin 4 × Fin 4

structure Counts where
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq, Repr

def emptyCounts : Counts := ⟨0, 0, 0⟩

def addCharge (s : Counts) (g : Charge) : Counts :=
  ⟨s.one + if g = 1 then 1 else 0,
   s.two + if g = 2 then 1 else 0,
   s.three + if g = 3 then 1 else 0⟩

def lineageCount (s : Counts) : ℕ := s.one + s.two + s.three

/-- The six possible unordered charge-pair types; zero rates are removed. -/
def moves (s : Counts) : List (ℕ × Counts) :=
  [(s.one.choose 2, ⟨s.one - 2, s.two, s.three⟩),
   (s.two.choose 2, ⟨s.one, s.two - 2, s.three⟩),
   (s.three.choose 2, ⟨s.one, s.two, s.three - 2⟩),
   (s.one * s.two, ⟨s.one - 1, s.two - 1, s.three + 1⟩),
   (s.one * s.three, ⟨s.one - 1, s.two + 1, s.three - 1⟩),
   (s.two * s.three, ⟨s.one + 1, s.two - 1, s.three - 1⟩)].filter
      (fun x => 0 < x.1)

/-- Coalescence exit rate plus the JC Fourier killing rate. -/
def exitRate (r : ℕ) (s : Counts) : ℕ :=
  (lineageCount s).choose 2 + r * lineageCount s

/-- Root first-event recurrence; five steps suffice for five sampled taxa. -/
def rootMoment : ℕ → Counts → ℚ
  | 0, s => if lineageCount s = 0 then 1 else 0
  | fuel + 1, s =>
      if lineageCount s = 0 then 1 else
      ((moves s).map (fun x => (x.1 : ℚ) * rootMoment fuel x.2)).sum /
        (exitRate 1 s : ℚ)

/-- Coefficients of an exponential polynomial in elapsed time. -/
abbrev ExpPoly := List (ℕ × ℚ)

/-- Convolution with exp(-a t); each term is an exact evaluated integral. -/
def convolve (a : ℕ) (m : ℕ) (p : ExpPoly) : ExpPoly :=
  p.flatMap fun term =>
    let v : ℚ := (m : ℚ) * term.2 / ((a : ℚ) - (term.1 : ℚ))
    [(term.1, v), (a, -v)]

/-- Backward first-event calculation, with no matrix entries hard-coded. -/
def edgePoly : ℕ → ℕ → (Counts → ℚ) → Counts → ExpPoly
  | 0, r, terminal, s => [(exitRate r s, terminal s)]
  | fuel + 1, r, terminal, s =>
      (exitRate r s, terminal s) ::
        (moves s).flatMap (fun x =>
          convolve (exitRate r s) x.1 (edgePoly fuel r terminal x.2))

/-- At elapsed time log(2), all exponential factors are rational. -/
def atLogTwo (p : ExpPoly) : ℚ :=
  (p.map fun term => term.2 / (2 : ℚ) ^ term.1).sum

def edgeMoment (r : ℕ) (terminal : Counts → ℚ) (s : Counts) : ℚ :=
  atLogTwo (edgePoly 5 r terminal s)

/-- The three internal populations, youngest to oldest, have rates 1,1,r. -/
def reducedMoment (r : ℕ) (a b c d e : Charge) : ℚ :=
  if (((a ^^^ b) ^^^ c) ^^^ d) ^^^ e = 0 then
    edgeMoment 1
      (fun s => edgeMoment 1
        (fun t => edgeMoment r
          (fun u => rootMoment 5 (addCharge u a)) (addCharge t b))
        (addCharge s c))
      (addCharge (addCharge emptyCounts d) e)
  else 0

def reducedFlatQ : Matrix Pair Triple ℚ :=
  fun ab cde => reducedMoment 2 ab.1 ab.2 cde.1 cde.2.1 cde.2.2

noncomputable def reducedFlat : Matrix Pair Triple ℝ :=
  reducedFlatQ.map fun q => (q : ℝ)

/-- Positive terminal factors for node ages 1,2,3,4 in log(2) units. -/
def pendant (t : ℕ) (g : Charge) : ℚ := if g = 0 then 1 else 1 / 2 ^ t

def rowPendantQ (ab : Pair) : ℚ := pendant 4 ab.1 * pendant 3 ab.2
def colPendantQ (cde : Triple) : ℚ :=
  pendant 2 cde.1 * pendant 1 cde.2.1 * pendant 1 cde.2.2

noncomputable def rowPendant (ab : Pair) : ℝ := rowPendantQ ab
noncomputable def colPendant (cde : Triple) : ℝ := colPendantQ cde

/-- Actual Fourier flattening, including every positive pendant rate. -/
noncomputable def actualFourier : Matrix Pair Triple ℝ :=
  Matrix.diagonal rowPendant * reducedFlat * Matrix.diagonal colPendant

def rowsZero : Fin 4 → Pair := ![(0, 0), (1, 1), (2, 2), (3, 3)]
def colsZero : Fin 4 → Triple := ![(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3)]
def rowsOne : Fin 4 → Pair := ![(0, 1), (1, 0), (2, 3), (3, 2)]
def colsOne : Fin 4 → Triple := ![(0, 0, 1), (0, 2, 3), (1, 1, 1), (1, 2, 2)]

def permuteCharge (h x : Charge) : Charge :=
  if x = 0 ∨ h = 1 then x else if x = 1 then h else if x = h then 1 else x

/-- The second index labels the total-charge block. -/
def selectedRow (ih : BlockIndex) : Pair :=
  if ih.2 = 0 then rowsZero ih.1 else
    (permuteCharge ih.2 (rowsOne ih.1).1, permuteCharge ih.2 (rowsOne ih.1).2)

def selectedCol (ih : BlockIndex) : Triple :=
  if ih.2 = 0 then colsZero ih.1 else
    (permuteCharge ih.2 (colsOne ih.1).1,
     permuteCharge ih.2 (colsOne ih.1).2.1,
     permuteCharge ih.2 (colsOne ih.1).2.2)

def certificateZero : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 5089/15360, 5089/15360, 5089/15360;
     1/12, 16001/573440, 1142353/41287680, 1142353/41287680;
     1/12, 1142353/41287680, 16001/573440, 1142353/41287680;
     1/12, 1142353/41287680, 1142353/41287680, 16001/573440]

def certificateOne : Matrix (Fin 4) (Fin 4) ℚ :=
  !![49/960, 1537/61440, 6856349/183500800, 1368326711/39636172800;
     1/48, 377/36864, 629641/41287680, 13972531/990904320;
     17/2304, 156193/41287680, 107043449/19818086400, 67356701/13212057600;
     17/2304, 156193/41287680, 107043449/19818086400, 101045009/19818086400]

def certificateBlocks (h : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  if h = 0 then certificateZero else certificateOne

def walsh : Matrix Charge Charge ℝ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

noncomputable def walshPair : Matrix Pair Pair ℝ := Matrix.kronecker walsh walsh
noncomputable def walshTriple : Matrix Triple Triple ℝ := Matrix.kronecker walsh walshPair

/-- Inverse Walsh transform: the literal 16 by 64 site-pattern flattening. -/
noncomputable def siteFlattening : Matrix Pair Triple ℝ :=
  ((1 / 1024 : ℝ) • walshPair) * actualFourier * walshTriple

end QuintetRankChallenge

/- Source module: QuintetRank.Certificate -/
namespace QuintetRankChallenge

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- This is a finite, kernel-reducible rational calculation of the model.
It checks the whole selected minor, not merely the determinants of an assumed
table. No `native_decide`, custom axiom, or imported certificate is used. -/
theorem model_minor_eq_certificate :
    reducedFlatQ.submatrix selectedRow selectedCol = Matrix.blockDiagonal certificateBlocks := by
  sorry

theorem selected_rows_bijective : Function.Bijective selectedRow := by
  sorry

theorem selected_columns_injective : Function.Injective selectedCol := by
  sorry

theorem certificate_zero_det :
    certificateZero.det = (160296856817 : ℚ) / 7038197350156940083200 := by
  sorry

theorem certificate_one_det :
    certificateOne.det = (27403040569 : ℚ) / 11119547447836518824017920000 := by
  sorry

theorem certificate_blocks_det_ne_zero (h : Fin 4) :
    (certificateBlocks h).det ≠ 0 := by
  sorry

theorem model_minor_det_ne_zero :
    (reducedFlatQ.submatrix selectedRow selectedCol).det ≠ 0 := by
  sorry

theorem real_model_minor_det_ne_zero :
    (reducedFlat.submatrix selectedRow selectedCol).det ≠ 0 := by
  sorry

theorem reduced_flat_rank_sixteen : reducedFlat.rank = 16 := by
  sorry

theorem reduced_flat_not_rank_ten : ¬ reducedFlat.rank ≤ 10 := by
  sorry

end QuintetRankChallenge

/- Source module: QuintetRank.Transport -/
namespace QuintetRankChallenge

open scoped Kronecker

theorem row_pendant_ne_zero (ab : Pair) : rowPendant ab ≠ 0 := by
  sorry

theorem col_pendant_ne_zero (cde : Triple) : colPendant cde ≠ 0 := by
  sorry

theorem row_pendant_det_ne_zero : (Matrix.diagonal rowPendant).det ≠ 0 := by
  sorry

theorem col_pendant_det_ne_zero : (Matrix.diagonal colPendant).det ≠ 0 := by
  sorry

theorem actual_fourier_rank_sixteen : actualFourier.rank = 16 := by
  sorry

theorem walsh_det : walsh.det = 16 := by
  sorry

theorem walsh_pair_det_ne_zero : walshPair.det ≠ 0 := by
  sorry

theorem walsh_triple_det_ne_zero : walshTriple.det ≠ 0 := by
  sorry

theorem scaled_walsh_pair_det_ne_zero :
    (((1 / 1024 : ℝ) • walshPair)).det ≠ 0 := by
  sorry

/-- The literal site-pattern flattening, not only its Fourier certificate. -/
theorem site_flattening_rank_sixteen : siteFlattening.rank = 16 := by
  sorry

theorem site_flattening_not_rank_ten : ¬ siteFlattening.rank ≤ 10 := by
  sorry

/-- Nonzero leaf channels preserve any flattening rank. -/
theorem invertible_leaf_transport {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (L : Matrix I I ℝ) (R : Matrix J J ℝ)
    (hL : L.det ≠ 0) (hR : R.det ≠ 0) : (L * A * R).rank = A.rank := by
  sorry

end QuintetRankChallenge

/- Source module: QuintetRank.Structure -/
namespace QuintetRankChallenge

open scoped BigOperators Topology

def unorderedIndex : Pair → Fin 10 := fun x =>
  ![![0, 1, 2, 3], ![1, 4, 5, 6], ![2, 5, 7, 8], ![3, 6, 8, 9]] x.1 x.2

def unorderedRepresentative : Fin 10 → Pair :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1),
    (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

theorem representative_cases (ab : Pair) :
    unorderedRepresentative (unorderedIndex ab) = ab ∨
      unorderedRepresentative (unorderedIndex ab) = (ab.2, ab.1) := by
  sorry

noncomputable def unorderedSelector : Matrix Pair (Fin 10) ℝ :=
  fun ab k => if unorderedIndex ab = k then 1 else 0

/-- The rooted-cherry exchangeability calculation has exactly ten row types. -/
theorem symmetric_pair_rank_le_ten {J : Type*} [Fintype J]
    (A : Matrix Pair J ℝ) (h : ∀ a b j, A (a, b) j = A (b, a) j) :
    A.rank ≤ 10 := by
  sorry

/-- Separate pendant channels do not destroy the rooted-cherry upper bound. -/
theorem cherry_with_leaf_channels_rank_le_ten {J : Type*} [Fintype J]
    (A : Matrix Pair J ℝ) (L : Matrix Pair Pair ℝ) (R : Matrix J J ℝ)
    (h : ∀ a b j, A (a, b) j = A (b, a) j) : (L * A * R).rank ≤ 10 := by
  sorry

section Marginalization

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def marginalMatrix (A : Matrix I (J × K) ℝ) : Matrix I J ℝ :=
  fun i j => ∑ k, A i (j, k)

noncomputable def marginalKernel : Matrix (J × K) J ℝ := by
  classical
  exact fun jk j => if jk.1 = j then 1 else 0

theorem marginal_as_product (A : Matrix I (J × K) ℝ) :
    marginalMatrix A = A * marginalKernel := by
  sorry

theorem marginal_rank_le (A : Matrix I (J × K) ℝ) :
    (marginalMatrix A).rank ≤ A.rank := by
  sorry

theorem full_rank_lifts_from_marginal (A : Matrix I (J × K) ℝ)
    (h : (marginalMatrix A).rank = Fintype.card I) : A.rank = Fintype.card I := by
  sorry

end Marginalization

/-- A nonzero selected minor persists on a neighborhood of the witness. -/
theorem nonzero_minor_near {X : Type*} [TopologicalSpace X]
    (A : X → Matrix Pair Triple ℝ) (x₀ : X) (hA : Continuous A)
    (h₀ : A x₀ = reducedFlat) :
    ∀ᶠ x in 𝓝 x₀, ((A x).submatrix selectedRow selectedCol).det ≠ 0 := by
  sorry

theorem full_rank_near {X : Type*} [TopologicalSpace X]
    (A : X → Matrix Pair Triple ℝ) (x₀ : X) (hA : Continuous A)
    (h₀ : A x₀ = reducedFlat) : ∀ᶠ x in 𝓝 x₀, (A x).rank = 16 := by
  sorry

end QuintetRankChallenge

/- Source module: QuintetRank.Genericity -/
set_option autoImplicit false

namespace QuintetRankChallenge

open Set Filter
open scoped Topology

/-- The analytic identity principle turns a single nonzero witness into density
of nonzero values throughout an open connected parameter domain. -/
theorem analytic_nonzero_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (w : E) (hw : w ∈ U) (hfw : f w ≠ 0) :
    U ⊆ closure {x | x ∈ U ∧ f x ≠ 0} := by
  sorry

/-- Generic rank sixteen for any analytic parameterization containing the
explicit witness. The model's analyticity and its embedding remain explicit
hypotheses; no stochastic-model identification is hidden in this theorem. -/
theorem analytic_full_rank_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix Pair Triple ℝ) (U : Set E) (hU : IsOpen U)
    (hconn : IsPreconnected U)
    (hminor : AnalyticOnNhd ℝ
      (fun x => ((A x).submatrix selectedRow selectedCol).det) U)
    (w : E) (hw : w ∈ U) (hAw : A w = reducedFlat) :
    U ⊆ closure {x | x ∈ U ∧ (A x).rank = 16} := by
  sorry

end QuintetRankChallenge
