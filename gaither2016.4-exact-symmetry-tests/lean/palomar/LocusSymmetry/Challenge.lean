import Mathlib

/- Independent targets; the intentional proof holes are benchmark statements. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

namespace LocusSymmetry

abbrev Site (k : ℕ) := Fin k × Fin k × Fin k × Fin k

def swapSite {k : ℕ} (x : Site k) : Site k :=
  (x.1, x.2.1, x.2.2.2, x.2.2.1)

/-- One representative of every nontrivial site-pattern swap orbit. -/
abbrev Coord (k : ℕ) := {x : Site k // x.2.2.1 < x.2.2.2}

def siteContrast {k : ℕ} (x : Site k) (q : Coord k) : ℤ :=
  (if x = q.val then 1 else 0) - (if swapSite x = q.val then 1 else 0)

abbrev Locus (k m : ℕ) := Fin m → Site k
abbrev Data (k : ℕ) (L : Type*) (lengths : L → ℕ) :=
  (i : L) → Locus k (lengths i)
abbrev Signs (L : Type*) := L → Bool

def signValue (b : Bool) : ℤ := if b then -1 else 1

def flipLocus {k m : ℕ} (x : Locus k m) : Locus k m := swapSite ∘ x

def flipData {k : ℕ} {L : Type*} {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) : Data k L lengths :=
  fun i j => if s i then swapSite (x i j) else x i j

def xorSigns {L : Type*} (s t : Signs L) : Signs L :=
  fun i => Bool.xor (s i) (t i)

def locusContrast {k m : ℕ} (x : Locus k m) (q : Coord k) : ℤ :=
  ∑ j, siteContrast (x j) q

def dataContrast {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) (q : Coord k) : ℤ :=
  ∑ i, locusContrast (x i) q

/-- Integer statistic. The raw frequency statistic of Gaither--Kubatko is S/M. -/
def rawScore {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : ℤ := ∑ q, |dataContrast x q|

def signedScore {J L : Type*} [Fintype J] [Fintype L]
    (c : L → J → ℤ) (s : Signs L) : ℤ :=
  ∑ j, |∑ i, signValue (s i) * c i j|

def tailCount {A B : Type*} [Fintype A] [LinearOrder B]
    (f : A → B) (t : B) : ℕ :=
  (Finset.univ.filter fun a => t ≤ f a).card

def rankP {A B : Type*} [Fintype A] [LinearOrder B]
    (f : A → B) (a : A) : ℝ :=
  (tailCount f (f a) : ℝ) / (Fintype.card A : ℝ)

def orbitP {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : ℝ :=
  (tailCount (fun s : Signs L => rawScore (flipData s x)) (rawScore x) : ℝ) /
    (Fintype.card (Signs L) : ℝ)

def rejectionMass {A : Type*} [Fintype A] (w : A → ℝ)
    (p : A → ℝ) (alpha : ℝ) : ℝ :=
  ∑ x, w x * if p x ≤ alpha then 1 else 0

def productLaw {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ) (x : Data k L lengths) : ℝ :=
  ∏ i, w i (x i)

/-- The complete list of signed sums; repeated vectors retain their multiplicity. -/
def signedSums {J : Type*} : List (J → ℤ) → List (J → ℤ)
  | [] => [0]
  | v :: vs => (signedSums vs).map (fun z => v + z) ++
      (signedSums vs).map (fun z => -v + z)

def listSignSum {J : Type*} (vs : List (J → ℤ))
    (s : Signs (Fin vs.length)) : J → ℤ :=
  fun j => ∑ i : Fin vs.length, signValue (s i) * (vs.get i) j

def vectorScore {J : Type*} [Fintype J] (v : J → ℤ) : ℤ := ∑ j, |v j|

def histogram {J : Type*} [Fintype J] (vs : List (J → ℤ)) (t : ℤ) : ℕ :=
  ((signedSums vs).filter fun z => vectorScore z = t).length

def signedTailProbability {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (t : ℤ) : ℝ :=
  (((signedSums vs).filter fun z => t ≤ vectorScore z).length : ℝ) /
    (2 ^ vs.length : ℝ)

def subsetScore (r : ℕ) (a : Finset (Fin r)) : ℕ :=
  Int.natAbs (2 * (a.card : ℤ) - r)

def foldedPolynomial (r : ℕ) : Polynomial ℕ :=
  ∑ u ∈ Finset.range (r + 1),
    (r.choose u) • (Polynomial.X ^ Int.natAbs (2 * (u : ℤ) - r))

def groupedScore {J : Type*} [Fintype J] (r : J → ℕ)
    (a : (j : J) → Finset (Fin (r j))) : ℕ :=
  ∑ j, subsetScore (r j) (a j)

/-- One-site loci, indexed by their occupied pattern-pair and occurrence. -/
def groupedData {k : ℕ} (r : Coord k → ℕ)
    (a : (q : Coord k) → Finset (Fin (r q))) :
    Data k (Sigma fun q : Coord k => Fin (r q)) (fun _ => 1) :=
  fun i _ => if i.2 ∈ a i.1 then i.1.val else swapSite i.1.val

/-- An oriented loopless finite graph; parallel edges are permitted. -/
structure EdgeData (V E : Type*) where
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e

def cutSize {V E : Type*} [Fintype E] (g : EdgeData V E) (s : Signs V) : ℕ :=
  (Finset.univ.filter fun e => s (g.left e) ≠ s (g.right e)).card

/-- Edge e uses a fresh first-taxon state and the pair 0,1 at the last two taxa. -/
def edgeCoord {m : ℕ} (e : Fin m) : Coord (m + 2) :=
  ⟨(⟨e.val + 2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩),
    by simp⟩

def fixedSite (k : ℕ) : Site (k + 2) :=
  (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)

/-- Actual graph-encoding alignments; each vertex is one locus of m sites. -/
def graphData {V : Type*} [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) : Data (m + 2) V (fun _ => m) :=
  fun v e => if v = g.left e then (edgeCoord e).val
    else if v = g.right e then swapSite (edgeCoord e).val else fixedSite m

/-- Explicit bijection from all independent flips to the within-pair subsets. -/
def groupSignsEquiv {J : Type*} [Fintype J] (r : J → ℕ) :
    Signs (Sigma fun j : J => Fin (r j)) ≃ ((j : J) → Finset (Fin (r j))) where
  toFun s j := Finset.univ.filter fun i => s ⟨j, i⟩ = true
  invFun a i := decide (i.2 ∈ a i.1)
  left_inv s := by
    funext i
    rcases i with ⟨j, i⟩
    simp
  right_inv a := by
    funext j
    ext i
    simp

def realSignedScore {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Signs I) : ℝ :=
  ∑ j, |∑ i, (signValue (s i) : ℝ) * c i j|

def matrixScore {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ := realSignedScore c (fun _ => false)

def matrixEnergy {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ := ∑ i, ∑ j, (c i j) ^ 2

def realSignTail {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (t : ℝ) : ℝ :=
  (tailCount (realSignedScore c) t : ℝ) / (Fintype.card (Signs I) : ℝ)

/-- Polynomial-time conservative p-value, with S=0 handled without division. -/
def energyCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ :=
  if matrixScore c = 0 then 1 else
    min 1 ((Fintype.card J : ℝ) * matrixEnergy c / (matrixScore c) ^ 2)

def activeCoordinates {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : Finset J :=
  Finset.univ.filter fun j => ∃ i, c i j ≠ 0

def activeCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : ℝ :=
  if matrixScore c = 0 then 1 else
    min 1 (((activeCoordinates c).card : ℝ) * matrixEnergy c / (matrixScore c) ^ 2)

def alignmentCertificate {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : ℝ :=
  activeCertificate (fun i q => (locusContrast (x i) q : ℝ))

end LocusSymmetry
-- END SHARED DEFINITIONS

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace LocusSymmetryChallenge
open LocusSymmetry

/-- Lemma 2.1. -/
theorem rawScore_action {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) :
    rawScore (flipData s x) = signedScore (fun i q => locusContrast (x i) q) s := by
  sorry

/-- Lemma 2.2. -/
theorem rankP_count_bound {A B : Type*} [Fintype A] [Nonempty A] [LinearOrder B]
    (f : A → B) (alpha : ℝ) (ha : 0 ≤ alpha) :
    ((Finset.univ.filter fun a => rankP f a ≤ alpha).card : ℝ) ≤
      alpha * (Fintype.card A : ℝ) := by
  sorry

/-- Theorem 2.3. -/
theorem invariant_law_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : Data k L lengths → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (winv : ∀ s x, w (flipData s x) = w x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass w orbitP alpha ≤ alpha := by
  sorry

/-- Theorem 2.3. -/
theorem productLaw_invariant {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (hsym : ∀ i x, w i (flipLocus x) = w i x)
    (s : Signs L) (x : Data k L lengths) :
    productLaw w (flipData s x) = productLaw w x := by
  sorry

/-- Theorem 2.3. -/
theorem productLaw_normalized {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (hnorm : ∀ i, ∑ x, w i x = 1) :
    (∑ x : Data k L lengths, productLaw w x) = 1 := by
  sorry

/-- Theorem 2.3. -/
theorem independent_locus_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (wnonneg : ∀ i x, 0 ≤ w i x)
    (wnorm : ∀ i, ∑ x, w i x = 1)
    (wsym : ∀ i x, w i (flipLocus x) = w i x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass (productLaw w) orbitP alpha ≤ alpha := by
  sorry

/-- Theorem 3.1. -/
theorem foldedPolynomial_subsets (r : ℕ) :
    foldedPolynomial r =
      ∑ a : Finset (Fin r), (Polynomial.X : Polynomial ℕ) ^ subsetScore r a := by
  sorry

/-- Theorem 3.1. -/
theorem site_factorization {J : Type*} [Fintype J] (r : J → ℕ) :
    (∏ j, foldedPolynomial (r j)) =
      ∑ a : (j : J) → Finset (Fin (r j)),
        (Polynomial.X : Polynomial ℕ) ^ groupedScore r a := by
  sorry

/-- Theorem 3.1. -/
theorem site_histogram_coefficient {J : Type*} [Fintype J] (r : J → ℕ) (t : ℕ) :
    (∏ j, foldedPolynomial (r j)).coeff t =
      (Finset.univ.filter fun a : (j : J) → Finset (Fin (r j)) =>
        groupedScore r a = t).card := by
  sorry

/-- Theorem 3.1. -/
theorem grouped_orientation_count {J : Type*} [Fintype J] (r : J → ℕ) :
    Fintype.card ((j : J) → Finset (Fin (r j))) = 2 ^ (∑ j, r j) := by
  sorry

/-- Theorem 3.1. -/
theorem groupedData_score {k : ℕ} (r : Coord k → ℕ)
    (a : (q : Coord k) → Finset (Fin (r q))) :
    rawScore (groupedData r a) = (groupedScore r a : ℤ) := by
  sorry

/-- Theorem 3.1. -/
theorem groupedData_flip {k : ℕ} (r : Coord k → ℕ)
    (s : Signs (Sigma fun q : Coord k => Fin (r q))) :
    flipData s (groupedData r (fun _ => ∅)) = groupedData r (groupSignsEquiv r s) := by
  sorry

/-- Theorem 4.1. -/
theorem signedSums_length {J : Type*} (vs : List (J → ℤ)) :
    (signedSums vs).length = 2 ^ vs.length := by
  sorry

/-- Theorem 4.1. -/
theorem signedSums_count_step {J : Type*} [Fintype J]
    (v z : J → ℤ) (vs : List (J → ℤ)) :
    (signedSums (v :: vs)).count z =
      (signedSums vs).count (z - v) + (signedSums vs).count (z + v) := by
  sorry

/-- Theorem 4.1. -/
theorem signedSums_count_signs {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (z : J → ℤ) :
    (signedSums vs).count z =
      (Finset.univ.filter fun s : Signs (Fin vs.length) => listSignSum vs s = z).card := by
  sorry

/-- Theorem 4.1. -/
theorem signedSums_ofFn {J : Type*} (n : ℕ) (c : Fin n → J → ℤ)
    (s : Signs (Fin n)) :
    listSignSum (List.ofFn c) (fun i => s (Fin.cast (by simp) i)) =
      fun j => ∑ i : Fin n, signValue (s i) * c i j := by
  sorry

/-- Theorem 4.1; Proposition 5.1. -/
theorem zero_row_doubles {J : Type*} [Fintype J]
    (z : J → ℤ) (vs : List (J → ℤ)) :
    (signedSums ((0 : J → ℤ) :: vs)).count z = 2 * (signedSums vs).count z := by
  sorry

/-- Proposition 5.1. -/
theorem zero_row_tail_probability {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (t : ℤ) :
    signedTailProbability ((0 : J → ℤ) :: vs) t = signedTailProbability vs t := by
  sorry

/-- Theorem 4.2. -/
theorem graph_score_cut {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (s : Signs V) :
    rawScore (flipData s (graphData g)) = 2 * (cutSize g s : ℤ) := by
  sorry

/-- Theorem 4.2. -/
theorem graph_threshold_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (K : ℕ) :
    (∃ s : Signs V, 2 * (K : ℤ) ≤ rawScore (flipData s (graphData g))) ↔
      ∃ s : Signs V, K ≤ cutSize g s := by
  sorry

/-- Proposition 5.1. -/
theorem orbitP_floor {k : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    {lengths : L → ℕ} (x : Data k L lengths) :
    (2 : ℝ) / (2 ^ Fintype.card L : ℝ) ≤ orbitP x := by
  sorry

/-- Proposition 5.1. -/
theorem single_locus_pvalue {k m : ℕ} (x : Data k (Fin 1) (fun _ => m)) :
    orbitP x = 1 := by
  sorry

/-- Proposition 5.1. -/
theorem independent_repetitions_pvalue (r : ℕ) (hr : 0 < r) :
    rankP (subsetScore r) Finset.univ = (2 : ℝ) / (2 ^ r : ℝ) := by
  sorry

/-- Proposition 5.1. -/
theorem linked_repetition_rejects (r : ℕ) (hr : 0 < r) (alpha : ℝ)
    (ha : (2 : ℝ) / (2 ^ r : ℝ) ≤ alpha) :
    rejectionMass (fun _ : Bool => (1 / 2 : ℝ))
      (fun b => rankP (subsetScore r) (if b then Finset.univ else ∅)) alpha = 1 := by
  sorry

/-- Theorem 6.1. -/
theorem signed_second_moment {I : Type*} [Fintype I] (a : I → ℝ) :
    (∑ s : Signs I, (∑ i, (signValue (s i) : ℝ) * a i) ^ 2) =
      (Fintype.card (Signs I) : ℝ) * ∑ i, (a i) ^ 2 := by
  sorry

/-- Theorem 6.1. -/
theorem realSignTail_energy_bound {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (t : ℝ) (ht : 0 < t) :
    realSignTail c t ≤ (Fintype.card J : ℝ) * matrixEnergy c / t ^ 2 := by
  sorry

/-- Theorem 6.1. -/
theorem realSignedScore_restrict {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0)
    (eps : Signs I) :
    realSignedScore c eps = realSignedScore (fun i (j : s) => c i j) eps := by
  sorry

/-- Theorem 6.1. -/
theorem matrixEnergy_restrict {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0) :
    matrixEnergy c = matrixEnergy (fun i (j : s) => c i j) := by
  sorry

/-- Theorem 6.1. -/
theorem realSignTail_support_bound {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0)
    (t : ℝ) (ht : 0 < t) :
    realSignTail c t ≤ (s.card : ℝ) * matrixEnergy c / t ^ 2 := by
  sorry

/-- Theorem 6.1. -/
theorem realSignTail_le_activeCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : realSignTail c (matrixScore c) ≤ activeCertificate c := by
  sorry

/-- Theorem 6.1. -/
theorem activeCertificate_le_energyCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : activeCertificate c ≤ energyCertificate c := by
  sorry

/-- Theorem 6.1. -/
theorem orbitP_le_alignmentCertificate {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) : orbitP x ≤ alignmentCertificate x := by
  sorry

/-- Theorem 6.1. -/
theorem alignmentCertificate_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : Data k L lengths → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (winv : ∀ s x, w (flipData s x) = w x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass w alignmentCertificate alpha ≤ alpha := by
  sorry

/-- Lemma 6.2. -/
theorem siteContrast_l1_le_one {k : ℕ} (x : Site k) :
    (∑ q : Coord k, |siteContrast x q|) ≤ 1 := by
  sorry

/-- Lemma 6.2. -/
theorem locusContrast_l1_le_length {k m : ℕ} (x : Locus k m) :
    (∑ q : Coord k, |locusContrast x q|) ≤ (m : ℤ) := by
  sorry

/-- Lemma 6.2. -/
theorem locusContrast_energy_le_length_sq {k m : ℕ} (x : Locus k m) :
    (∑ q : Coord k, (locusContrast x q : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
  sorry

/-- Lemma 6.2. -/
theorem alignmentEnergy_le_sum_length_sq {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) :
    matrixEnergy (fun i q => (locusContrast (x i) q : ℝ)) ≤
      ∑ i, (lengths i : ℝ) ^ 2 := by
  sorry

/-- Lemma 6.2. -/
theorem alignmentEnergy_le_card_mul_bound_sq {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) (b : ℝ)
    (hb : 0 ≤ b) (hlength : ∀ i, (lengths i : ℝ) ≤ b) :
    matrixEnergy (fun i q => (locusContrast (x i) q : ℝ)) ≤
      (Fintype.card L : ℝ) * b ^ 2 := by
  sorry

/-- Theorem 6.3. -/
theorem energyCertificate_rejects_of_signal {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (a b alpha : ℝ)
    (ha : 0 < a) (hb : matrixEnergy c ≤ b)
    (hsignal : a ≤ matrixScore c)
    (hthreshold : (Fintype.card J : ℝ) * b ≤ alpha * a ^ 2)
    (halpha : 0 ≤ alpha) : energyCertificate c ≤ alpha := by
  sorry

/-- Theorem 6.3. -/
theorem certificate_power_from_centered_budget {A I J : Type*}
    [Fintype A] [Fintype I] [Fintype J]
    (w : A → ℝ) (c : A → I → J → ℝ) (mu : J → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (B E delta alpha : ℝ) (hdelta : 0 < delta) (halpha : 0 ≤ alpha)
    (hsignal : delta ≤ ∑ j, |mu j|)
    (henergy : ∀ x, matrixEnergy (c x) ≤ E)
    (hbudget : (∑ x, w x * ∑ j, ((∑ i, c x i j) - mu j) ^ 2) ≤ B)
    (hlevel : 4 * (Fintype.card J : ℝ) * E ≤ alpha * delta ^ 2) :
    (∑ x, w x * if alpha < energyCertificate (c x) then 1 else 0) ≤
      4 * (Fintype.card J : ℝ) * B / delta ^ 2 := by
  sorry

/-- Theorem 7.1. -/
theorem true_label_unique_nonrejected {A : Type*}
    (p : A → ℝ) (truth : A) (alpha : ℝ)
    (htrue : alpha < p truth)
    (hwrong : ∀ a, a ≠ truth → p a ≤ alpha) :
    ∀ a, alpha < p a ↔ a = truth := by
  sorry

/-- Theorem 7.1. -/
theorem wrong_unique_implies_true_rejected {Q A : Type*}
    (p : Q → A → ℝ) (truth : Q → A) (alpha : ℝ)
    (h : ∃ q a, a ≠ truth q ∧ alpha < p q a ∧
      ∀ b, b ≠ a → p q b ≤ alpha) :
    ∃ q, p q (truth q) ≤ alpha := by
  sorry

/-- Theorem 7.1. -/
theorem wrong_unique_mass_bound {Ω Q A : Type*}
    [Fintype Ω] [Fintype Q] [Fintype A]
    (w : Ω → ℝ) (wnonneg : ∀ x, 0 ≤ w x)
    (p : Ω → Q → A → ℝ) (truth : Q → A)
    (alpha : ℝ) (_ha : 0 ≤ alpha)
    (hvalid : ∀ q, rejectionMass w (fun x => p x q (truth q)) alpha ≤ alpha) :
    (∑ x, w x * if ∃ q a, a ≠ truth q ∧ alpha < p x q a ∧
        ∀ b, b ≠ a → p x q b ≤ alpha then (1 : ℝ) else 0) ≤
      (Fintype.card Q : ℝ) * alpha := by
  sorry

end LocusSymmetryChallenge
