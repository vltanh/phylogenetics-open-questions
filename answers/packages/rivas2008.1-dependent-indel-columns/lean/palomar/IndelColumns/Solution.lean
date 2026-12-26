module

public import IndelColumns.Verified

public section

open scoped BigOperators Matrix

namespace IndelColumnsCertificate
open IndelColumns

variable {S A O : Type*} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]

theorem adjacent_deletion_joint (g l : ℝ) :
    g * maskStep g l true true = g^2 + l * g * (1 - g) :=
  IndelColumnsVerified.adjacent_deletion_joint g l

theorem stationarity_mask (g l : ℝ) (y : Bool) :
    ∑ x, maskStationary g x * maskStep g l x y = maskStationary g y :=
  IndelColumnsVerified.stationarity_mask g l y

omit [DecidableEq A] in
theorem tree_law_good {k : ℕ} (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (g l : Fin k → ℝ)
    (emit : O × Masks k → A → ℝ) (blank : A)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : originConditions r iota choices)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hl : ∀ i, 0 ≤ l i ∧ l i < 1)
    (he : ∀ s a, 0 ≤ emit s a) (hs : ∀ s, (∑ a, emit s a) = 1) :
    Good (treeLaw r p iota choices g l emit blank) :=
  IndelColumnsVerified.tree_law_good r p iota choices g l emit blank hp0 hp1 hq hg hl he hs

omit [Fintype O] in
theorem root_coin_split (r : O) (p : ℝ) (iota : O → ℝ)
    (choices : Matrix O O ℝ) (o : O) (hiota : iota o < 1) :
    originStep r p iota choices o r / (1 - iota o) = p ∧
    originStop p iota o / (1 - iota o) = 1 - p :=
  IndelColumnsVerified.root_coin_split r p iota choices o hiota

theorem persistent_dependence {g l : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hl : 0 < l) :
    g^2 < g * maskStep g l true true :=
  IndelColumnsVerified.persistent_dependence hg0 hg1 hl

omit [DecidableEq S] in
theorem dimension_from_rank {X : Type*} [Fintype X] [DecidableEq X]
    (left : Matrix X S ℝ) (right : Matrix S X ℝ) (joint : Matrix X X ℝ)
    (factor : left * right = joint) : joint.rank ≤ Fintype.card S :=
  IndelColumnsVerified.dimension_from_rank left right joint factor

omit [DecidableEq S] in
theorem anchored_dimension {k : ℕ} (p : ℝ) (g l : Fin k → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hgl : openMaskParameters g l)
    (left : Matrix (Masks k) S ℝ) (right : Matrix S (Masks k) ℝ)
    (hfact : left * right = anchoredTwo p g l) : 2^k ≤ Fintype.card S :=
  IndelColumnsVerified.anchored_dimension p g l hp0 hp1 hgl left right hfact

end IndelColumnsCertificate
