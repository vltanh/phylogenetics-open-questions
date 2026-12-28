module

public import SparseSeptet.Main
public import SparseSeptet.Reconstruct
public import SparseSeptet.Levels

@[expose] public section
namespace SparseSeptetChallenge
open SparseSeptet

theorem all_sextet_supports_six :
    ∀ k ∈ allSextets, (keySupport k).card = 6 := by
  exact SparseSeptet.all_sextet_supports_six

theorem row_keys_valid :
    ∀ i : CycleIndex, ∀ k ∈ cycleKeys (rowLab i), k ∈ allSextets := by
  exact SparseSeptet.row_keys_valid

theorem star_keys_valid : ∀ i : Fin 4, starKey i ∈ allSextets := by
  exact SparseSeptet.star_keys_valid

theorem map_key_support {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) = (keySupport k).image lab := by
  exact SparseSeptet.map_key_support lab k

theorem mapped_support_six {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (k : CoordKey) (hk : k ∈ allSextets) :
    (keySupport (mapKey lab k)).card = 6 := by
  exact SparseSeptet.mapped_support_six lab hinj k hk

theorem mapped_support_subset {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) ⊆ Finset.univ.image lab := by
  exact SparseSeptet.mapped_support_subset lab k

theorem cycle_zero (w : CoordKey → ℚ) (lab : Fin 7 → Fin 7)
    (h : ∀ k ∈ cycleKeys lab, w k = 0) : cycleValue w lab = 0 := by
  exact SparseSeptet.cycle_zero w lab h

theorem zero_table (w : CoordKey → ℚ)
    (h : ∀ k ∈ allSextets, w k = 0) : septetTwice w = 0 := by
  exact SparseSeptet.zero_table w h

theorem candidate_iff {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (Q : Finset α) (hQU : Q ⊆ U) (hQ : Q.card = 7) :
    Q ∈ candidateSupports U S ↔ ∃ T ∈ S, T ⊆ Q := by
  exact SparseSeptet.candidate_iff U S hS Q hQU hQ

theorem sparse_omission_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (w : Key α → ℚ) (hw : supportedBy S w)
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (hlab : ∀ i, lab i ∈ U)
    (hmiss : Finset.univ.image lab ∉ candidateSupports U S) :
    septetTwice (fun k => w (mapKey lab k)) = 0 := by
  exact SparseSeptet.sparse_omission_exact U S hS w hw lab hinj hlab hmiss

theorem unique_owner {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (rank : Finset α → ℕ)
    (hrank : Set.InjOn rank (S : Set (Finset α))) (Q : Finset α)
    (h : ∃ T ∈ S, T ⊆ Q) : ∃! T, owns S rank T Q := by
  exact SparseSeptet.unique_owner S rank hrank Q h

theorem unique_extension {α : Type*} [DecidableEq α]
    (T Q : Finset α) (hT : T.card = 6) (hQ : Q.card = 7) (hTQ : T ⊆ Q) :
    ∃! x, x ∉ T ∧ insert x T = Q := by
  exact SparseSeptet.unique_extension T Q hT hQ hTQ

theorem candidate_visits_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    candidateVisits U S = S.card * (U.card - 6) := by
  exact SparseSeptet.candidate_visits_exact U S hS

theorem candidate_count_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    (candidateSupports U S).card ≤ S.card * (U.card - 6) := by
  exact SparseSeptet.candidate_count_bound U S hS

theorem evaluation_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    35280 * (candidateSupports U S).card ≤ 35280 * (S.card * (U.card - 6)) := by
  exact SparseSeptet.evaluation_budget U S hS

theorem total_probe_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    7 * candidateVisits U S + 35280 * (candidateSupports U S).card ≤
      35287 * (S.card * (U.card - 6)) := by
  exact SparseSeptet.total_probe_budget U S hS

theorem owner_probes_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 6).card = 7 := by
  exact SparseSeptet.owner_probes_per_support Q hQ

theorem constant_table (c : ℚ) (hc : 0 ≤ c) : septetTwice (fun _ => c) = c := by
  exact SparseSeptet.constant_table c hc

theorem septets_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 3).card = 35 := by
  exact SparseSeptet.septets_per_support Q hQ

theorem dense_output_count {α : Type*} [DecidableEq α] (U : Finset α) :
    (U.powersetCard 7).card * (Nat.choose 7 3) = 35 * U.card.choose 7 := by
  exact SparseSeptet.dense_output_count U

theorem dense_alignment {α : Type*} [DecidableEq α] (U A B : Finset α)
    (ha : A ⊆ U) (hb : B ⊆ U) (hA : A.card = 3) (hB : B.card = 3)
    (hd : Disjoint A B) :
    (U.powersetCard 3).filter (binarySupport A B) = {A, B} ∧
    ((U.powersetCard 3).filter (binarySupport A B)).card = 2 := by
  exact SparseSeptet.dense_alignment U A B ha hb hA hB hd

theorem cycle_star (q : Fin 4 → ℚ) (i : CycleIndex) :
    cycleValue (starWeight q) (rowLab i) =
      q (bIndex (perm4 i.2 0)) + q (bIndex (perm4 i.2 3)) := by
  exact SparseSeptet.cycle_star q i

theorem star_formula (q : Fin 4 → ℚ) :
    septetTwice (starWeight q) = max 0 (pairMinimum q) := by
  exact SparseSeptet.star_formula q

theorem star_positive_iff (q : Fin 4 → ℚ) (hq : ∀ i, 0 ≤ q i) :
    0 < septetTwice (starWeight q) ↔
      ∀ i j : Fin 4, i ≠ j → q i ≠ 0 ∨ q j ≠ 0 := by
  exact SparseSeptet.star_positive_iff q hq

theorem dna_star_bridge : ∀ k, dnaWeight k = starWeight exampleQ k := by
  exact SparseSeptet.dna_star_bridge

theorem dna_counterexample : septetTwice dnaWeight / 6 = 1 / 6 := by
  exact SparseSeptet.dna_counterexample

theorem dna_zero_initial_sextets :
    ∀ k ∈ allSextets, (6 : Fin 7) ∉ keySupport k → dnaWeight k = 0 := by
  exact SparseSeptet.dna_zero_initial_sextets

theorem finite_min_mem (S : Finset ℚ) (hS : S.Nonempty) : finiteMin S ∈ S := by
  exact SparseSeptet.finite_min_mem S hS

theorem finite_min_le (S : Finset ℚ) (v : ℚ) (hv : v ∈ S) : finiteMin S ≤ v := by
  exact SparseSeptet.finite_min_le S v hv

theorem right_minimum_le {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T D E : Finset α)
    (hDE : D ⊆ E) (hD : D.card = 4) : rightMinimum f T E ≤ f T D := by
  exact SparseSeptet.right_minimum_le f T D E hDE hD

theorem right_minimum_witness {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T E : Finset α) (hE : 4 ≤ E.card) :
    ∃ D, D ⊆ E ∧ D.card = 4 ∧ rightMinimum f T E = f T D := by
  exact SparseSeptet.right_minimum_witness f T E hE

theorem right_minimum_nonnegative {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (T E : Finset α)
    (hE : 4 ≤ E.card) : 0 ≤ rightMinimum f T E := by
  exact SparseSeptet.right_minimum_nonnegative f hf T E hE

theorem extension_gap_nonnegative {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T D : Finset α) (x : α) (hD : D.card = 4) :
    0 ≤ extensionGap f T D x := by
  exact SparseSeptet.extension_gap_nonnegative f T D x hD

theorem gap_mem_full {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B T D : Finset α) (x : α)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hxA : x ∈ A) (hxT : x ∉ T) : extensionGap f T D x ∈ fullGaps f A B := by
  exact SparseSeptet.gap_mem_full f A B T D x hTA hT hDB hD hxA hxT

theorem positive_full_gap {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B T D : Finset α) (x : α)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hxA : x ∈ A) (hxT : x ∉ T) (hpos : 0 < balancedWeight f A B) :
    rightMinimum f T (insert x D) < f T D := by
  exact SparseSeptet.positive_full_gap f A B T D x hTA hT hDB hD hxA hxT hpos

theorem positive_certificate_weight {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (A B T D : Finset α) (hA : 4 ≤ A.card)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hpos : 0 < balancedWeight f A B) : 0 < f T D := by
  exact SparseSeptet.positive_certificate_weight f hf A B T D hA hTA hT hDB hD hpos

theorem full_split_decoder {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U A B T D : Finset α)
    (hAB : Disjoint A B) (hU : A ∪ B = U)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hmin : ∀ E, E ⊆ B → E.card = 4 → f T D ≤ f T E)
    (hpos : 0 < balancedWeight f A B) : decodeSide f U T D = A := by
  exact SparseSeptet.full_split_decoder f U A B T D hAB hU hTA hT hDB hD hmin hpos

theorem mem_full_certificates {α : Type*} [DecidableEq α]
    (U T D : Finset α) (r : α) (hrU : r ∈ U) :
    (T,D) ∈ fullCertificates U r ↔
      T ⊆ U ∧ T.card = 3 ∧ r ∈ T ∧ D ⊆ U \ T ∧ D.card = 4 := by
  exact SparseSeptet.mem_full_certificates U T D r hrU

theorem full_certificate_exists {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U A : Finset α) (r : α) (hAU : A ⊆ U) (hrA : r ∈ A)
    (hA : 4 ≤ A.card) (hB : 4 ≤ (U \ A).card)
    (hpos : 0 < balancedWeight f A (U \ A)) :
    ∃ c ∈ fullCertificates U r, 0 < f c.1 c.2 ∧ decodeSide f U c.1 c.2 = A := by
  exact SparseSeptet.full_certificate_exists f hf U A r hAU hrA hA hB hpos

theorem full_certificate_count {α : Type*} [DecidableEq α]
    (U : Finset α) (r : α) (hr : r ∈ U) :
    (fullCertificates U r).card ≤ (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  exact SparseSeptet.full_certificate_count U r hr

theorem positive_balanced_covered {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (U : Finset α) (r : α) :
    positiveBalancedSides f U r ⊆
      (positiveFullCertificates f U r).image (fun c => decodeSide f U c.1 c.2) := by
  exact SparseSeptet.positive_balanced_covered f hf U r

theorem positive_full_count_sparse {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (U : Finset α) (r : α) :
    (positiveBalancedSides f U r).card ≤ (positiveFullCertificates f U r).card := by
  exact SparseSeptet.positive_full_count_sparse f hf U r

theorem positive_full_count {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U : Finset α) (r : α) (hr : r ∈ U) :
    (positiveBalancedSides f U r).card ≤
      (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  exact SparseSeptet.positive_full_count f hf U r hr

theorem positive_certificate_count {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    (positiveFullCertificates f U r).card ≤
      (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  exact SparseSeptet.positive_certificate_count f U r hr

theorem full_decode_probe_budget {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    decodeProbeBudget U.card (positiveFullCertificates f U r).card ≤
      5 * U.card * ((U.card - 1).choose 2 * (U.card - 3).choose 4) := by
  exact SparseSeptet.full_decode_probe_budget f U r hr

theorem full_verification_probe_budget {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    verificationProbeBudget U.card (positiveFullCertificates f U r).card ≤
      48 * (U.card.choose 4) ^ 2 *
        ((U.card - 1).choose 2 * (U.card - 3).choose 4) := by
  exact SparseSeptet.full_verification_probe_budget f U r hr

theorem seed_coverage {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U H : Finset α) (r : α) (hh : H ⊆ U) (h5 : H.card = 5) :
    positiveBalancedSides f U r ⊆ seedOutput f U H r := by
  exact SparseSeptet.seed_coverage f hf U H r hh h5

theorem seed_count {α : Type*} [DecidableEq α] (U H : Finset α)
    (hh : H ⊆ U) (h5 : H.card = 5) :
    (seedPool U H).card ≤ 10 * (U.card - 3).choose 4 := by
  exact SparseSeptet.seed_count U H hh h5

theorem improved_count {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (hf : ∀ T D, 0 ≤ f T D) (U H : Finset α) (r : α) (hh : H ⊆ U) (h5 : H.card = 5) :
    (positiveBalancedSides f U r).card ≤ 10 * (U.card - 3).choose 4 := by
  exact SparseSeptet.improved_count f hf U H r hh h5

theorem children_cover {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : α → β) (d : α → γ) (U : Finset α) :
    CoversEight (children c d U) U := by
  exact SparseSeptet.children_cover c d U

theorem drop_card {α β : Type*} [DecidableEq α] [DecidableEq β] (c : α → β)
    (U : Finset α) (j : β) (hj : j ∈ U.image c) (h : (U.image c).card ≤ 8) :
    ((U.filter fun x => c x ≠ j).image c).card < 8 := by
  exact SparseSeptet.drop_card c U j hj h

theorem unique_parent {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : α → β) (d : α → γ) (U U' : Finset α) (I J : Finset γ)
    (h : (window d U I).image c = U.image c)
    (h' : (window d U' J).image c = U'.image c)
    (he : window d U I = window d U' J) : U.image c = U'.image c := by
  exact SparseSeptet.unique_parent c d U U' I J h h' he

theorem restricted_gaps {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (U A B : Finset α) (ha : A ⊆ U) (hb : B ⊆ U)
    (G : Finset (Finset α)) (hg : CoversEight G U) :
    fullGaps f A B =
      (usable G A B).biUnion (fun V => fullGaps f (A ∩ V) (B ∩ V)) := by
  exact SparseSeptet.restricted_gaps f U A B ha hb G hg

theorem combine_exact {α : Type*} [DecidableEq α] (f : SeptetTable α)
    (U A B : Finset α) (ha : A ⊆ U) (hb : B ⊆ U) (ha4 : 4 ≤ A.card) (hb4 : 4 ≤ B.card)
    (G : Finset (Finset α)) (hg : CoversEight G U)
    (table : Finset α → Finset α → Finset α → ℚ)
    (ht : ∀ V ∈ usable G A B, table V (A ∩ V) (B ∩ V) =
      balancedWeight f (A ∩ V) (B ∩ V)) :
    combine G A B table = balancedWeight f A B := by
  exact SparseSeptet.combine_exact f U A B ha hb ha4 hb4 G hg table ht

theorem nonnegative_gaps {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B : Finset α) (ha : 4 ≤ A.card) (hb : 4 ≤ B.card) :
    0 ≤ balancedWeight f A B := by
  exact SparseSeptet.nonnegative_gaps f A B ha hb

theorem local_query {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U H A : Finset α) (r : α) (hh : H ⊆ U) (h5 : H.card = 5)
    (ha : A ⊆ U) (hr : r ∈ A) (ha4 : 4 ≤ A.card) (hb4 : 4 ≤ (U \ A).card)
    (G : Finset (Finset α)) (hg : CoversEight G U)
    (table : Finset α → Finset α → Finset α → ℚ)
    (ht : ∀ V ∈ usable G A (U \ A), table V (A ∩ V) ((U \ A) ∩ V) =
      balancedWeight f (A ∩ V) ((U \ A) ∩ V)) :
    (if A ∈ seedOutput f U H r then combine G A (U \ A) table else 0) =
      balancedWeight f A (U \ A) := by
  exact SparseSeptet.local_query f hf U H A r hh h5 ha hr ha4 hb4 G hg table ht

theorem reconstruction {α ι : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (taxa seed : ι → Finset α) (anchor : ι → α)
    (rank : ι → ℕ) (childrenOf : ι → Finset (Finset α)) (next : ι → Finset α → ι)
    (ans : ι → Finset α → Finset α → ℚ)
    (symm : ∀ i A B, ans i A B = ans i B A)
    (leaf : ∀ i, (taxa i).card ≤ 8 → ∀ A ⊆ taxa i, 4 ≤ A.card →
      4 ≤ (taxa i \ A).card → ans i A (taxa i \ A) = balancedWeight f A (taxa i \ A))
    (node : ∀ i, 8 < (taxa i).card → seed i ⊆ taxa i ∧ (seed i).card = 5 ∧
      anchor i ∈ taxa i ∧ CoversEight (childrenOf i) (taxa i) ∧
      (∀ V ∈ childrenOf i, V ⊆ taxa i ∧ taxa (next i V) = V ∧ rank (next i V) < rank i) ∧
      ∀ A ⊆ taxa i, anchor i ∈ A → 4 ≤ A.card → 4 ≤ (taxa i \ A).card →
        ans i A (taxa i \ A) = if A ∈ seedOutput f (taxa i) (seed i) (anchor i)
          then combine (childrenOf i) A (taxa i \ A) (fun V => ans (next i V)) else 0)
    (j : ι) (A : Finset α) (ha : A ⊆ taxa j) (h4 : 4 ≤ A.card)
    (hb : 4 ≤ (taxa j \ A).card) :
    ans j A (taxa j \ A) = balancedWeight f A (taxa j \ A) := by
  exact SparseSeptet.reconstruction f hf taxa seed anchor rank childrenOf next ans symm leaf node j A ha h4 hb

theorem block_count {α : Type*} [DecidableEq α] (S : Finset α) (p : ℕ)
    (hs : 1 ≤ S.card) :
    (S.powerset.filter (fun J => J.card ≤ p)).card ≤ (p + 1) * S.card ^ p := by
  exact SparseSeptet.block_count S p hs

theorem level_bound (h p q : ℕ) (hp : q < p) :
    (∑ j ∈ Finset.range (h+1), levelCost h j p q) ≤ 2 * (2 ^ h) ^ p := by
  exact SparseSeptet.level_bound h p q hp

theorem work_space (h : ℕ) :
    (∑ j ∈ Finset.range (h+1), levelCost h j 8 5) ≤ 2 * (2 ^ h) ^ 8 ∧
    (∑ j ∈ Finset.range (h+1), levelCost h j 7 5) ≤ 2 * (2 ^ h) ^ 7 := by
  exact SparseSeptet.work_space h

end SparseSeptetChallenge
