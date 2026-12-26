module

public import EQSCherry.Main

/-! Source-reviewed, uncompiled proofs of the independent Challenge targets.
Challenge is deliberately not imported. Its definition names and theorem
headers are reproduced in the separate solution environment by the library. -/

@[expose] public section

namespace EQSCherryChallenge

open EQSCherry Finset
open scoped BigOperators
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem goodCount_zero (Q : List (Quartet α)) (x y : α) :
    goodCount Q x y = 0 ↔ ZeroGood Q x y := by
  exact EQSCherry.goodCount_zero Q x y

theorem leaf_tripod {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) {x : α} (hx : x ∈ U) :
    ∃ V, Tripod U S V ∧ {x} ∈ V := by
  exact EQSCherry.leaf_tripod hS hn hx

theorem common_tripod_cherry {U : Finset α} {S V : Finset (Finset α)}
    (hS : BinarySystem U S) (hV : Tripod U S V) {x y : α}
    (ne : x ≠ y) (hx : {x} ∈ V) (hy : {y} ∈ V) : Cherry S x y := by
  exact EQSCherry.common_tripod_cherry hS hV ne hx hy

theorem witness_separates {U : Finset α} {S V W : Finset (Finset α)}
    (hV : Tripod U S V) (hW : Tripod U S W) {q : Quartet α} {x y : α}
    (hx : {x} ∈ V) (hy : {y} ∈ W) (h : Connects V W q) : Separated q x y := by
  exact EQSCherry.witness_separates hV hW hx hy h

theorem displayed_not_separated {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {q : Quartet α} (hq : Displayed U S q)
    {x y : α} (hxy : Cherry S x y) : ¬Separated q x y := by
  exact EQSCherry.displayed_not_separated hS hq hxy

theorem zeroGood_iff_cherry {U : Finset α} {S : Finset (Finset α)} {Q : List (Quartet α)}
    (hS : BinarySystem U S) (hn : 4 ≤ U.card) (hQ : PathCover U S Q)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    ZeroGood Q x y ↔ Cherry S x y := by
  exact EQSCherry.zeroGood_iff_cherry hS hn hQ hx hy ne

theorem cherry_exists {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, Cherry S x y := by
  exact EQSCherry.cherry_exists hS hn

theorem quotient_system {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S) :
    BinarySystem (U.image f) (quotientSides U f S) := by
  exact EQSCherry.quotient_system hS f fib

theorem quotient_displayed {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S)
    {q : Quartet α} (hq : Displayed U S q) (hd : (q.map f).Distinct) :
    Displayed (U.image f) (quotientSides U f S) (q.map f) := by
  exact EQSCherry.quotient_displayed hS f fib hq hd

theorem lift_tripod {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {V : Finset (Finset β)}
    (hv : Tripod (U.image f) (quotientSides U f S) V) :
    Tripod U S (V.image (pull U f)) := by
  exact EQSCherry.lift_tripod f hv

theorem quotient_pathCover {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (f : α → β) (fib : SideFibers U f S)
    {Q : List (Quartet α)} (hQ : PathCover U S Q) :
    PathCover (U.image f) (quotientSides U f S) (quotientRecords f Q) := by
  exact EQSCherry.quotient_pathCover hS f fib hQ

theorem expand_quotient {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (ch : Cherry S x y) :
    expandSides U x y (quotientSides U (collapse x y) S) = S := by
  exact EQSCherry.expand_quotient hS hx hy ch

theorem three_taxon_sides {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : U.card=3) : S=trivialSides U := by
  exact EQSCherry.three_taxon_sides hS hn

theorem decoder_correct {U : Finset α} {S R : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hQ : PathCover U S Q)
    (run : Decodes U Q R) : R=S := by
  exact EQSCherry.decoder_correct hS hQ run

theorem decoder_exists {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : ∃ R, Decodes U Q R := by
  exact EQSCherry.decoder_exists hS hn hQ

theorem reconstruct_pathCover {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : Decodes U Q S ∧ ∀ R, Decodes U Q R → R=S := by
  exact EQSCherry.reconstruct_pathCover hS hn hQ

theorem zero_certificate_pair_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)}
    (safe : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ZeroGood Q x y → {x,y} ∈ S) :
    U.card.choose 2 ≤ 4*Q.length + (cherryPairs U S).card := by
  exact EQSCherry.zero_certificate_pair_bound safe

theorem cherry_count_bound {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 4 ≤ U.card) :
    2*(cherryPairs U S).card ≤ U.card := by
  exact EQSCherry.cherry_count_bound hS hn

theorem pathCover_record_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (hQ : PathCover U S Q) :
    U.card.choose 2 ≤ 4*Q.length+(cherryPairs U S).card ∧
      2*(cherryPairs U S).card ≤ U.card := by
  exact EQSCherry.pathCover_record_bound hS hn hQ

theorem quadratic_record_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (safe : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ZeroGood Q x y → {x,y} ∈ S) :
    U.card*(U.card-2) ≤ 8*Q.length := by
  exact EQSCherry.quadratic_record_bound hS hn safe

theorem pathCover_quadratic_bound {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 4 ≤ U.card)
    (hQ : PathCover U S Q) : U.card*(U.card-2) ≤ 8*Q.length := by
  exact EQSCherry.pathCover_quadratic_bound hS hn hQ

theorem doubling_charge_bound (s : ℕ → ℕ) (r n : ℕ)
    (start : 1 ≤ s 0) (step : ∀ i < r, 2*s i ≤ s (i+1))
    (finish : s r ≤ n) : 2^r ≤ n := by
  exact EQSCherry.doubling_charge_bound s r n start step finish

theorem amortized_move_bound (m n moves : ℕ) (hn : 0<n)
    (charges : Fin (4*m) → ℕ) (paid : moves ≤ ∑ i,charges i)
    (powers : ∀ i,2^(charges i) ≤ n) : moves ≤ 4*m*Nat.log2 n := by
  exact EQSCherry.amortized_move_bound m n moves hn charges paid powers

theorem weightedCover_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (cover : WeightedCover U S I w q coverage) :
    WeightedCover (U.image f) (quotientSides U f S) (weightedLive I f q) w
      (fun i => (q i).map f) coverage := by
  exact EQSCherry.weightedCover_quotient f hw cover

theorem weightedPollution_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α}
    (hw : ∀ i ∈ I, 0 ≤ w i) (valid : WeightedValid U I q)
    {V : Finset (Finset β)} (hV : Tripod (U.image f) (quotientSides U f S) V) :
    weightedMass (weightedLive I f q) w (fun i => BadAt V ((q i).map f)) ≤
      weightedMass I w (fun i => BadAt (V.image (pull U f)) (q i)) := by
  exact EQSCherry.weightedPollution_quotient f hw valid hV

theorem weightedMargin_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α}
    {coverage pollution : ℝ} (h : WeightedMargin U S I w q coverage pollution) :
    WeightedMargin (U.image f) (quotientSides U f S) (weightedLive I f q) w
      (fun i => (q i).map f) coverage pollution := by
  exact EQSCherry.weightedMargin_quotient f h

theorem weightedGood_cherry_le {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (h : WeightedMargin U S I w q coverage pollution)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ch : Cherry S x y) :
    weightedGood I w q x y ≤ pollution := by
  exact EQSCherry.weightedGood_cherry_le hS h hx hy ch

theorem weightedGood_noncherry_ge {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) (notch : ¬Cherry S x y) :
    coverage ≤ weightedGood I w q x y := by
  exact EQSCherry.weightedGood_noncherry_ge hS hn h hx hy ne notch

theorem minimumGood_cherry {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (minimum : MinimumGood U I w q x y) : Cherry S x y := by
  exact EQSCherry.minimumGood_cherry hS hn h gap hx hy ne minimum

theorem weighted_decoder_correct {U : Finset α} {S R : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (h : WeightedMargin U S I w q coverage pollution)
    (gap : pollution < coverage) (run : WeightedDecodes w U I q R) : R=S := by
  exact EQSCherry.weighted_decoder_correct hS h gap run

theorem weighted_decoder_exists {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage) :
    ∃ R, WeightedDecodes w U I q R := by
  exact EQSCherry.weighted_decoder_exists hS hn h gap

theorem weighted_reconstruct {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  exact EQSCherry.weighted_reconstruct hS hn h gap

theorem contamination_margin {U : Finset α} {S : Finset (Finset α)}
    {I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hw : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (sub : C ⊆ I)
    (clean : ∀ i ∈ C, Displayed U S (q i))
    (cover : WeightedCover U S C w q coverage)
    (budget : weightedMass (I \ C) w (fun _ => True) ≤ pollution) :
    WeightedMargin U S I w q coverage pollution := by
  exact EQSCherry.contamination_margin hS hw valid sub clean cover budget

theorem weighted_reconstruct_contaminated {U : Finset α} {S : Finset (Finset α)}
    {I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) (hw : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (sub : C ⊆ I)
    (clean : ∀ i ∈ C, Displayed U S (q i))
    (cover : WeightedCover U S C w q coverage)
    (budget : weightedMass (I \ C) w (fun _ => True) ≤ pollution)
    (gap : pollution < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  exact EQSCherry.weighted_reconstruct_contaminated hS hn hw valid sub clean cover budget gap

theorem weightedCover_delete {U : Finset α} {S : Finset (Finset α)}
    {P C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage deleted : ℝ}
    (hw : ∀ i ∈ P, 0 ≤ w i) (sub : C ⊆ P)
    (cover : WeightedCover U S P w q coverage)
    (budget : weightedMass (P \ C) w (fun _ => True) ≤ deleted) :
    WeightedCover U S C w q (coverage-deleted) := by
  exact EQSCherry.weightedCover_delete hw sub cover budget

theorem weighted_reconstruct_corrupted {U : Finset α} {S : Finset (Finset α)}
    {P I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage deleted inserted : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hwP : ∀ i ∈ P, 0 ≤ w i) (hwI : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (subP : C ⊆ P) (subI : C ⊆ I)
    (clean : ∀ i ∈ P, Displayed U S (q i))
    (cover : WeightedCover U S P w q coverage)
    (deletions : weightedMass (P \ C) w (fun _ => True) ≤ deleted)
    (insertions : weightedMass (I \ C) w (fun _ => True) ≤ inserted)
    (gap : deleted+inserted < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  exact EQSCherry.weighted_reconstruct_corrupted hS hn hwP hwI valid subP subI clean cover deletions insertions gap

theorem fourTaxon_binary : BinarySystem (univ : Finset (Fin 4)) fourTaxonSides := by
  exact EQSCherry.fourTaxon_binary

theorem fourTaxon_equal_margin (t : ℝ) :
    WeightedMargin (univ : Finset (Fin 4)) fourTaxonSides (univ : Finset (Fin 2))
      (fun _ => t) fourTaxonRecords t t ↔ 0 ≤ t := by
  exact EQSCherry.fourTaxon_equal_margin t

theorem fourTaxon_false_minimum (t : ℝ) (ht : 0 ≤ t) :
    MinimumGood (univ : Finset (Fin 4)) (univ : Finset (Fin 2))
      (fun _ => t) fourTaxonRecords 0 2 ∧ ¬Cherry fourTaxonSides 0 2 ∧
      weightedGood (univ : Finset (Fin 2)) (fun _ => t) fourTaxonRecords 0 1 = t ∧
      weightedGood (univ : Finset (Fin 2)) (fun _ => t) fourTaxonRecords 0 2 = t := by
  exact EQSCherry.fourTaxon_false_minimum t ht

theorem fourTaxon_wrong_run (t : ℝ) (ht : 0 ≤ t) :
    ∃ R, WeightedDecodes (fun _ : Fin 2 => t) (univ : Finset (Fin 4))
      (univ : Finset (Fin 2)) fourTaxonRecords R ∧ R ≠ fourTaxonSides := by
  exact EQSCherry.fourTaxon_wrong_run t ht

theorem qmc_pair_projection {U : Finset α} {x y : α} {Q : List (Quartet α)}
    (valid : ∀ q ∈ Q, q.In U) :
    qmcSideRecords (U \ {x,y}) x Q = quotientRecords (collapse x y) Q := by
  exact EQSCherry.qmc_pair_projection valid

theorem qmc_pair_left_empty (x y : α) (Q : List (Quartet α)) :
    quotientRecords (qmcPairLeftMap x y) Q = [] := by
  exact EQSCherry.qmc_pair_left_empty x y Q

theorem qmc_pair_graft {U : Finset α} {x y : α} {R : Finset (Finset α)}
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (hR : BinarySystem (U.erase y) R) :
    qmcPairGraft U x y R = expandSides U x y R := by
  exact EQSCherry.qmc_pair_graft hx hy ne hR

theorem guarded_qmc_correct {U : Finset α} {S R : Finset (Finset α)}
    {Q : List (Quartet α)} {calls : ℕ}
    (hS : BinarySystem U S) (hQ : PathCover U S Q)
    (run : GuardedQMC U Q R calls) : R = S ∧ calls = 0 := by
  exact EQSCherry.guarded_qmc_correct hS hQ run

theorem guarded_qmc_exists {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : GuardedQMC U Q S 0 := by
  exact EQSCherry.guarded_qmc_exists hS hn hQ

end EQSCherryChallenge
