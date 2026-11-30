import SparseSeptet.FullDefs

set_option autoImplicit false
open SparseSeptet

namespace SparseSeptetChallenge

theorem all_sextet_supports_six :
    ∀ k ∈ allSextets, (keySupport k).card = 6 := by
  sorry

theorem row_keys_valid :
    ∀ i : CycleIndex, ∀ k ∈ cycleKeys (rowLab i), k ∈ allSextets := by
  sorry

theorem star_keys_valid : ∀ i : Fin 4, starKey i ∈ allSextets := by
  sorry

theorem map_key_support {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) = (keySupport k).image lab := by
  sorry

theorem mapped_support_six {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (k : CoordKey) (hk : k ∈ allSextets) :
    (keySupport (mapKey lab k)).card = 6 := by
  sorry

theorem mapped_support_subset {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) ⊆ Finset.univ.image lab := by
  sorry

theorem cycle_zero (w : CoordKey → ℚ) (lab : Fin 7 → Fin 7)
    (h : ∀ k ∈ cycleKeys lab, w k = 0) : cycleValue w lab = 0 := by
  sorry

theorem zero_table (w : CoordKey → ℚ)
    (h : ∀ k ∈ allSextets, w k = 0) : septetTwice w = 0 := by
  sorry

theorem candidate_iff {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (Q : Finset α) (hQU : Q ⊆ U) (hQ : Q.card = 7) :
    Q ∈ candidateSupports U S ↔ ∃ T ∈ S, T ⊆ Q := by
  sorry

theorem sparse_omission_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (w : Key α → ℚ) (hw : supportedBy S w)
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (hlab : ∀ i, lab i ∈ U)
    (hmiss : Finset.univ.image lab ∉ candidateSupports U S) :
    septetTwice (fun k => w (mapKey lab k)) = 0 := by
  sorry

theorem unique_owner {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (rank : Finset α → ℕ)
    (hrank : Set.InjOn rank (S : Set (Finset α))) (Q : Finset α)
    (h : ∃ T ∈ S, T ⊆ Q) : ∃! T, owns S rank T Q := by
  sorry

theorem unique_extension {α : Type*} [DecidableEq α]
    (T Q : Finset α) (hT : T.card = 6) (hQ : Q.card = 7) (hTQ : T ⊆ Q) :
    ∃! x, x ∉ T ∧ insert x T = Q := by
  sorry

theorem candidate_visits_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    candidateVisits U S = S.card * (U.card - 6) := by
  sorry

theorem candidate_count_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    (candidateSupports U S).card ≤ S.card * (U.card - 6) := by
  sorry

theorem evaluation_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    35280 * (candidateSupports U S).card ≤ 35280 * (S.card * (U.card - 6)) := by
  sorry

theorem total_probe_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    7 * candidateVisits U S + 35280 * (candidateSupports U S).card ≤
      35287 * (S.card * (U.card - 6)) := by
  sorry

theorem constant_table (c : ℚ) (hc : 0 ≤ c) : septetTwice (fun _ => c) = c := by
  sorry

theorem septets_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 3).card = 35 := by
  sorry

theorem owner_probes_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 6).card = 7 := by
  sorry

theorem dense_output_count {α : Type*} [DecidableEq α] (U : Finset α) :
    (U.powersetCard 7).card * (Nat.choose 7 3) = 35 * U.card.choose 7 := by
  sorry

theorem cycle_star (q : Fin 4 → ℚ) (i : CycleIndex) :
    cycleValue (starWeight q) (rowLab i) =
      q (bIndex (perm4 i.2 0)) + q (bIndex (perm4 i.2 3)) := by
  sorry

theorem star_formula (q : Fin 4 → ℚ) :
    septetTwice (starWeight q) = max 0 (pairMinimum q) := by
  sorry

theorem star_positive_iff (q : Fin 4 → ℚ) (hq : ∀ i, 0 ≤ q i) :
    0 < septetTwice (starWeight q) ↔
      ∀ i j : Fin 4, i ≠ j → q i ≠ 0 ∨ q j ≠ 0 := by
  sorry

theorem dna_star_bridge : ∀ k, dnaWeight k = starWeight exampleQ k := by
  sorry

theorem dna_counterexample : septetTwice dnaWeight / 6 = 1 / 6 := by
  sorry

theorem dna_zero_initial_sextets :
    ∀ k ∈ allSextets, (6 : Fin 7) ∉ keySupport k → dnaWeight k = 0 := by
  sorry

theorem finite_min_mem (S : Finset ℚ) (hS : S.Nonempty) : finiteMin S ∈ S := by
  sorry

theorem finite_min_le (S : Finset ℚ) (v : ℚ) (hv : v ∈ S) : finiteMin S ≤ v := by
  sorry

theorem right_minimum_le {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T D E : Finset α)
    (hDE : D ⊆ E) (hD : D.card = 4) : rightMinimum f T E ≤ f T D := by
  sorry

theorem right_minimum_witness {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T E : Finset α) (hE : 4 ≤ E.card) :
    ∃ D, D ⊆ E ∧ D.card = 4 ∧ rightMinimum f T E = f T D := by
  sorry

theorem right_minimum_nonnegative {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (T E : Finset α)
    (hE : 4 ≤ E.card) : 0 ≤ rightMinimum f T E := by
  sorry

theorem extension_gap_nonnegative {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T D : Finset α) (x : α) (hD : D.card = 4) :
    0 ≤ extensionGap f T D x := by
  sorry

theorem gap_mem_full {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B T D : Finset α) (x : α)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hxA : x ∈ A) (hxT : x ∉ T) : extensionGap f T D x ∈ fullGaps f A B := by
  sorry

theorem positive_full_gap {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B T D : Finset α) (x : α)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hxA : x ∈ A) (hxT : x ∉ T) (hpos : 0 < balancedWeight f A B) :
    rightMinimum f T (insert x D) < f T D := by
  sorry

theorem positive_certificate_weight {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (A B T D : Finset α) (hA : 4 ≤ A.card)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hpos : 0 < balancedWeight f A B) : 0 < f T D := by
  sorry

theorem full_split_decoder {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U A B T D : Finset α)
    (hAB : Disjoint A B) (hU : A ∪ B = U)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hmin : ∀ E, E ⊆ B → E.card = 4 → f T D ≤ f T E)
    (hpos : 0 < balancedWeight f A B) : decodeSide f U T D = A := by
  sorry

theorem mem_full_certificates {α : Type*} [DecidableEq α]
    (U T D : Finset α) (r : α) (hrU : r ∈ U) :
    (T,D) ∈ fullCertificates U r ↔
      T ⊆ U ∧ T.card = 3 ∧ r ∈ T ∧ D ⊆ U \ T ∧ D.card = 4 := by
  sorry

theorem full_certificate_exists {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U A : Finset α) (r : α) (hAU : A ⊆ U) (hrA : r ∈ A)
    (hA : 4 ≤ A.card) (hB : 4 ≤ (U \ A).card)
    (hpos : 0 < balancedWeight f A (U \ A)) :
    ∃ c ∈ fullCertificates U r, 0 < f c.1 c.2 ∧ decodeSide f U c.1 c.2 = A := by
  sorry

theorem full_certificate_count {α : Type*} [DecidableEq α]
    (U : Finset α) (r : α) (hr : r ∈ U) :
    (fullCertificates U r).card ≤ (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  sorry

theorem positive_balanced_covered {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (U : Finset α) (r : α) :
    positiveBalancedSides f U r ⊆
      (positiveFullCertificates f U r).image (fun c => decodeSide f U c.1 c.2) := by
  sorry

theorem positive_full_count_sparse {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (U : Finset α) (r : α) :
    (positiveBalancedSides f U r).card ≤ (positiveFullCertificates f U r).card := by
  sorry

theorem positive_full_count {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U : Finset α) (r : α) (hr : r ∈ U) :
    (positiveBalancedSides f U r).card ≤
      (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  sorry

theorem positive_certificate_count {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    (positiveFullCertificates f U r).card ≤
      (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  sorry

theorem full_decode_probe_budget {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    decodeProbeBudget U.card (positiveFullCertificates f U r).card ≤
      5 * U.card * ((U.card - 1).choose 2 * (U.card - 3).choose 4) := by
  sorry

theorem full_verification_probe_budget {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    verificationProbeBudget U.card (positiveFullCertificates f U r).card ≤
      48 * (U.card.choose 4) ^ 2 *
        ((U.card - 1).choose 2 * (U.card - 3).choose 4) := by
  sorry

end SparseSeptetChallenge
