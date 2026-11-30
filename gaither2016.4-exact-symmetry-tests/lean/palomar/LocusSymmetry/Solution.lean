import LocusSymmetry.Main

/- Source-reviewed proof draft; compilation and axiom audit have not been run. -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace LocusSymmetryChallenge
open LocusSymmetry

/-- Lemma 2.1. -/
theorem rawScore_action {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) :
    rawScore (flipData s x) = signedScore (fun i q => locusContrast (x i) q) s := by
  exact LocusSymmetry.rawScore_action s x

/-- Lemma 2.2. -/
theorem rankP_count_bound {A B : Type*} [Fintype A] [Nonempty A] [LinearOrder B]
    (f : A → B) (alpha : ℝ) (ha : 0 ≤ alpha) :
    ((Finset.univ.filter fun a => rankP f a ≤ alpha).card : ℝ) ≤
      alpha * (Fintype.card A : ℝ) := by
  exact LocusSymmetry.rankP_count_bound f alpha ha

/-- Theorem 2.3. -/
theorem invariant_law_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : Data k L lengths → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (winv : ∀ s x, w (flipData s x) = w x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass w orbitP alpha ≤ alpha := by
  exact LocusSymmetry.invariant_law_size w wnonneg wnorm winv alpha ha

/-- Theorem 2.3. -/
theorem productLaw_invariant {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (hsym : ∀ i x, w i (flipLocus x) = w i x)
    (s : Signs L) (x : Data k L lengths) :
    productLaw w (flipData s x) = productLaw w x := by
  exact LocusSymmetry.productLaw_invariant w hsym s x

/-- Theorem 2.3. -/
theorem productLaw_normalized {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (hnorm : ∀ i, ∑ x, w i x = 1) :
    (∑ x : Data k L lengths, productLaw w x) = 1 := by
  exact LocusSymmetry.productLaw_normalized w hnorm

/-- Theorem 2.3. -/
theorem independent_locus_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (wnonneg : ∀ i x, 0 ≤ w i x)
    (wnorm : ∀ i, ∑ x, w i x = 1)
    (wsym : ∀ i x, w i (flipLocus x) = w i x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass (productLaw w) orbitP alpha ≤ alpha := by
  exact LocusSymmetry.independent_locus_size w wnonneg wnorm wsym alpha ha

/-- Theorem 3.1. -/
theorem foldedPolynomial_subsets (r : ℕ) :
    foldedPolynomial r =
      ∑ a : Finset (Fin r), (Polynomial.X : Polynomial ℕ) ^ subsetScore r a := by
  exact LocusSymmetry.foldedPolynomial_subsets r

/-- Theorem 3.1. -/
theorem site_factorization {J : Type*} [Fintype J] (r : J → ℕ) :
    (∏ j, foldedPolynomial (r j)) =
      ∑ a : (j : J) → Finset (Fin (r j)),
        (Polynomial.X : Polynomial ℕ) ^ groupedScore r a := by
  exact LocusSymmetry.site_factorization r

/-- Theorem 3.1. -/
theorem site_histogram_coefficient {J : Type*} [Fintype J] (r : J → ℕ) (t : ℕ) :
    (∏ j, foldedPolynomial (r j)).coeff t =
      (Finset.univ.filter fun a : (j : J) → Finset (Fin (r j)) =>
        groupedScore r a = t).card := by
  exact LocusSymmetry.site_histogram_coefficient r t

/-- Theorem 3.1. -/
theorem grouped_orientation_count {J : Type*} [Fintype J] (r : J → ℕ) :
    Fintype.card ((j : J) → Finset (Fin (r j))) = 2 ^ (∑ j, r j) := by
  exact LocusSymmetry.grouped_orientation_count r

/-- Theorem 3.1. -/
theorem groupedData_score {k : ℕ} (r : Coord k → ℕ)
    (a : (q : Coord k) → Finset (Fin (r q))) :
    rawScore (groupedData r a) = (groupedScore r a : ℤ) := by
  exact LocusSymmetry.groupedData_score r a

/-- Theorem 3.1. -/
theorem groupedData_flip {k : ℕ} (r : Coord k → ℕ)
    (s : Signs (Sigma fun q : Coord k => Fin (r q))) :
    flipData s (groupedData r (fun _ => ∅)) = groupedData r (groupSignsEquiv r s) := by
  exact LocusSymmetry.groupedData_flip r s

/-- Theorem 4.1. -/
theorem signedSums_length {J : Type*} (vs : List (J → ℤ)) :
    (signedSums vs).length = 2 ^ vs.length := by
  exact LocusSymmetry.signedSums_length vs

/-- Theorem 4.1. -/
theorem signedSums_count_step {J : Type*} [Fintype J]
    (v z : J → ℤ) (vs : List (J → ℤ)) :
    (signedSums (v :: vs)).count z =
      (signedSums vs).count (z - v) + (signedSums vs).count (z + v) := by
  exact LocusSymmetry.signedSums_count_step v z vs

/-- Theorem 4.1. -/
theorem signedSums_count_signs {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (z : J → ℤ) :
    (signedSums vs).count z =
      (Finset.univ.filter fun s : Signs (Fin vs.length) => listSignSum vs s = z).card := by
  exact LocusSymmetry.signedSums_count_signs vs z

/-- Theorem 4.1. -/
theorem signedSums_ofFn {J : Type*} (n : ℕ) (c : Fin n → J → ℤ)
    (s : Signs (Fin n)) :
    listSignSum (List.ofFn c) (fun i => s (Fin.cast (by simp) i)) =
      fun j => ∑ i : Fin n, signValue (s i) * c i j := by
  exact LocusSymmetry.signedSums_ofFn n c s

/-- Theorem 4.1; Proposition 5.1. -/
theorem zero_row_doubles {J : Type*} [Fintype J]
    (z : J → ℤ) (vs : List (J → ℤ)) :
    (signedSums ((0 : J → ℤ) :: vs)).count z = 2 * (signedSums vs).count z := by
  exact LocusSymmetry.zero_row_doubles z vs

/-- Proposition 5.1. -/
theorem zero_row_tail_probability {J : Type*} [Fintype J]
    (vs : List (J → ℤ)) (t : ℤ) :
    signedTailProbability ((0 : J → ℤ) :: vs) t = signedTailProbability vs t := by
  exact LocusSymmetry.zero_row_tail_probability vs t

/-- Theorem 4.2. -/
theorem graph_score_cut {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (s : Signs V) :
    rawScore (flipData s (graphData g)) = 2 * (cutSize g s : ℤ) := by
  exact LocusSymmetry.graph_score_cut g s

/-- Theorem 4.2. -/
theorem graph_threshold_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (K : ℕ) :
    (∃ s : Signs V, 2 * (K : ℤ) ≤ rawScore (flipData s (graphData g))) ↔
      ∃ s : Signs V, K ≤ cutSize g s := by
  exact LocusSymmetry.graph_threshold_iff g K

/-- Proposition 5.1. -/
theorem orbitP_floor {k : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    {lengths : L → ℕ} (x : Data k L lengths) :
    (2 : ℝ) / (2 ^ Fintype.card L : ℝ) ≤ orbitP x := by
  exact LocusSymmetry.orbitP_floor x

/-- Proposition 5.1. -/
theorem single_locus_pvalue {k m : ℕ} (x : Data k (Fin 1) (fun _ => m)) :
    orbitP x = 1 := by
  exact LocusSymmetry.single_locus_pvalue x

/-- Proposition 5.1. -/
theorem independent_repetitions_pvalue (r : ℕ) (hr : 0 < r) :
    rankP (subsetScore r) Finset.univ = (2 : ℝ) / (2 ^ r : ℝ) := by
  exact LocusSymmetry.independent_repetitions_pvalue r hr

/-- Proposition 5.1. -/
theorem linked_repetition_rejects (r : ℕ) (hr : 0 < r) (alpha : ℝ)
    (ha : (2 : ℝ) / (2 ^ r : ℝ) ≤ alpha) :
    rejectionMass (fun _ : Bool => (1 / 2 : ℝ))
      (fun b => rankP (subsetScore r) (if b then Finset.univ else ∅)) alpha = 1 := by
  exact LocusSymmetry.linked_repetition_rejects r hr alpha ha

/-- Theorem 6.1. -/
theorem signed_second_moment {I : Type*} [Fintype I] (a : I → ℝ) :
    (∑ s : Signs I, (∑ i, (signValue (s i) : ℝ) * a i) ^ 2) =
      (Fintype.card (Signs I) : ℝ) * ∑ i, (a i) ^ 2 := by
  exact LocusSymmetry.signed_second_moment a

/-- Theorem 6.1. -/
theorem realSignTail_energy_bound {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (t : ℝ) (ht : 0 < t) :
    realSignTail c t ≤ (Fintype.card J : ℝ) * matrixEnergy c / t ^ 2 := by
  exact LocusSymmetry.realSignTail_energy_bound c t ht

/-- Theorem 6.1. -/
theorem realSignedScore_restrict {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0)
    (eps : Signs I) :
    realSignedScore c eps = realSignedScore (fun i (j : s) => c i j) eps := by
  exact LocusSymmetry.realSignedScore_restrict c s hz eps

/-- Theorem 6.1. -/
theorem matrixEnergy_restrict {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0) :
    matrixEnergy c = matrixEnergy (fun i (j : s) => c i j) := by
  exact LocusSymmetry.matrixEnergy_restrict c s hz

/-- Theorem 6.1. -/
theorem realSignTail_support_bound {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0)
    (t : ℝ) (ht : 0 < t) :
    realSignTail c t ≤ (s.card : ℝ) * matrixEnergy c / t ^ 2 := by
  exact LocusSymmetry.realSignTail_support_bound c s hz t ht

/-- Theorem 6.1. -/
theorem realSignTail_le_activeCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : realSignTail c (matrixScore c) ≤ activeCertificate c := by
  exact LocusSymmetry.realSignTail_le_activeCertificate c

/-- Theorem 6.1. -/
theorem activeCertificate_le_energyCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : activeCertificate c ≤ energyCertificate c := by
  exact LocusSymmetry.activeCertificate_le_energyCertificate c

/-- Theorem 6.1. -/
theorem orbitP_le_alignmentCertificate {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) : orbitP x ≤ alignmentCertificate x := by
  exact LocusSymmetry.orbitP_le_alignmentCertificate x

/-- Theorem 6.1. -/
theorem alignmentCertificate_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : Data k L lengths → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (winv : ∀ s x, w (flipData s x) = w x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass w alignmentCertificate alpha ≤ alpha := by
  exact LocusSymmetry.alignmentCertificate_size w wnonneg wnorm winv alpha ha

/-- Lemma 6.2. -/
theorem siteContrast_l1_le_one {k : ℕ} (x : Site k) :
    (∑ q : Coord k, |siteContrast x q|) ≤ 1 := by
  exact LocusSymmetry.siteContrast_l1_le_one x

/-- Lemma 6.2. -/
theorem locusContrast_l1_le_length {k m : ℕ} (x : Locus k m) :
    (∑ q : Coord k, |locusContrast x q|) ≤ (m : ℤ) := by
  exact LocusSymmetry.locusContrast_l1_le_length x

/-- Lemma 6.2. -/
theorem locusContrast_energy_le_length_sq {k m : ℕ} (x : Locus k m) :
    (∑ q : Coord k, (locusContrast x q : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
  exact LocusSymmetry.locusContrast_energy_le_length_sq x

/-- Lemma 6.2. -/
theorem alignmentEnergy_le_sum_length_sq {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) :
    matrixEnergy (fun i q => (locusContrast (x i) q : ℝ)) ≤
      ∑ i, (lengths i : ℝ) ^ 2 := by
  exact LocusSymmetry.alignmentEnergy_le_sum_length_sq x

/-- Lemma 6.2. -/
theorem alignmentEnergy_le_card_mul_bound_sq {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) (b : ℝ)
    (hb : 0 ≤ b) (hlength : ∀ i, (lengths i : ℝ) ≤ b) :
    matrixEnergy (fun i q => (locusContrast (x i) q : ℝ)) ≤
      (Fintype.card L : ℝ) * b ^ 2 := by
  exact LocusSymmetry.alignmentEnergy_le_card_mul_bound_sq x b hb hlength

/-- Theorem 6.3. -/
theorem energyCertificate_rejects_of_signal {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (a b alpha : ℝ)
    (ha : 0 < a) (hb : matrixEnergy c ≤ b)
    (hsignal : a ≤ matrixScore c)
    (hthreshold : (Fintype.card J : ℝ) * b ≤ alpha * a ^ 2)
    (halpha : 0 ≤ alpha) : energyCertificate c ≤ alpha := by
  exact LocusSymmetry.energyCertificate_rejects_of_signal c a b alpha ha hb hsignal hthreshold halpha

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
  exact LocusSymmetry.certificate_power_from_centered_budget w c mu wnonneg wnorm B E delta alpha hdelta halpha hsignal henergy hbudget hlevel

/-- Theorem 7.1. -/
theorem true_label_unique_nonrejected {A : Type*}
    (p : A → ℝ) (truth : A) (alpha : ℝ)
    (htrue : alpha < p truth)
    (hwrong : ∀ a, a ≠ truth → p a ≤ alpha) :
    ∀ a, alpha < p a ↔ a = truth := by
  exact LocusSymmetry.true_label_unique_nonrejected p truth alpha htrue hwrong

/-- Theorem 7.1. -/
theorem wrong_unique_implies_true_rejected {Q A : Type*}
    (p : Q → A → ℝ) (truth : Q → A) (alpha : ℝ)
    (h : ∃ q a, a ≠ truth q ∧ alpha < p q a ∧
      ∀ b, b ≠ a → p q b ≤ alpha) :
    ∃ q, p q (truth q) ≤ alpha := by
  exact LocusSymmetry.wrong_unique_implies_true_rejected p truth alpha h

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
  exact LocusSymmetry.wrong_unique_mass_bound w wnonneg p truth alpha _ha hvalid

end LocusSymmetryChallenge
