module

public import EQSCherry.Main

/-! Source-reviewed, uncompiled proofs of the independent Challenge targets.
Challenge is deliberately not imported. Its definition names and theorem
headers are reproduced in the separate solution environment by the library. -/

@[expose] public section

namespace EQSCherryChallenge

open EQSCherry Finset
open scoped BigOperators
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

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

end EQSCherryChallenge
