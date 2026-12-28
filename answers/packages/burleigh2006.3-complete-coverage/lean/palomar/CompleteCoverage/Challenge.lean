import Mathlib

namespace CompleteCoverageChallenge

universe u v

section Definitions
/-!
Finite, literal rooted binary trees, tree restriction, and the two-comb family.
The empty value is an internal convenience for pruning; valid nonempty values
have exactly two nonempty children at every internal vertex.
-/


noncomputable section

inductive Tree (α : Type u) where
  | empty : Tree α
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

variable {α : Type u} [DecidableEq α]

def join : Tree α → Tree α → Tree α
  | .empty, t => t
  | t, .empty => t
  | s, t => .fork s t

def leaves : Tree α → Finset α
  | .empty => ∅
  | .leaf a => {a}
  | .fork s t => leaves s ∪ leaves t

def Valid : Tree α → Prop
  | .empty => True
  | .leaf _ => True
  | .fork s t => s ≠ .empty ∧ t ≠ .empty ∧ Valid s ∧ Valid t ∧
      Disjoint (leaves s) (leaves t)

def Clade (C : Finset α) : Tree α → Prop
  | .empty => False
  | .leaf a => C = {a}
  | .fork s t => C = leaves s ∪ leaves t ∨ Clade C s ∨ Clade C t

instance (C : Finset α) (t : Tree α) : Decidable (Clade C t) := by
  induction t with
  | empty => exact inferInstanceAs (Decidable False)
  | leaf a => exact inferInstanceAs (Decidable (C = {a}))
  | fork s t ihs iht =>
      letI := ihs
      letI := iht
      exact inferInstanceAs
        (Decidable (C = leaves s ∪ leaves t ∨ Clade C s ∨ Clade C t))

def restrict (keep : α → Bool) : Tree α → Tree α
  | .empty => .empty
  | .leaf a => if keep a then .leaf a else .empty
  | .fork s t => join (restrict keep s) (restrict keep t)

/-- A right comb. Its nontrivial clades are its suffixes. -/
def comb : List α → Tree α
  | [] => .empty
  | a :: xs => join (.leaf a) (comb xs)

/-- c lists the target clade, d its complement. -/
def bicomb (c d : List α) (b : α → Bool) : Tree α :=
  join (comb ((c ++ d).filter b))
    (comb ((d ++ c).filter (fun x => !(b x))))

def flip (x : α) (b : α → Bool) : α → Bool :=
  Function.update b x (!(b x))

def factor (b : Bool) : ℝ := if b then -1 else 1

section Finite
variable [Fintype α]

def sign (b : α → Bool) : ℝ := ∏ x, factor (b x)

def denominator (α : Type u) [Fintype α] : ℝ := 2 ^ Fintype.card α

/-- s is either 1 or -1; the two choices are uniform parity laws. -/
def maskMass (s : ℝ) (b : α → Bool) : ℝ :=
  (1 + s * sign b) / denominator α

def maskExpectation (s : ℝ) (f : (α → Bool) → ℝ) : ℝ :=
  ∑ b, maskMass s b * f b

def indicator (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

def cladeProbability (c d : List α) (s : ℝ) : ℝ :=
  maskExpectation s (fun b => indicator (Clade c.toFinset (bicomb c d b)))

def targetMask (C : Finset α) (x : α) : Bool := decide (x ∈ C)

/-- A complete record includes its mask. Zero weights permit absent mask types. -/
def observedExpectation (c d : List α) (w : (α → Bool) → ℝ)
    (s : ℝ) (f : (α → Bool) → Tree α → ℝ) : ℝ :=
  ∑ keep, w keep * maskExpectation s
    (fun b => f keep (restrict keep (bicomb c d b)))

end Finite

/-- Exact Bernoulli count expectation, recursively enumerating all draws. -/
def bernoulliExpectation (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => (1-p) * bernoulliExpectation p m f +
      p * bernoulliExpectation p m (fun k => f (k+1))

/-- Probability that a strict majority of m independent draws contains C. -/
def majoritySupport (m : ℕ) (p : ℝ) : ℝ :=
  bernoulliExpectation p m (fun k => if m < 2*k then 1 else 0)

end
end Definitions

open scoped BigOperators
section Laws
variable {α : Type u} [DecidableEq α] [Fintype α]

/-- Every finite distribution on actual full-taxon valid rooted trees. Repeated
atoms and zero weights are permitted; thus this includes every ordinary law. -/
structure Law (α : Type u) [DecidableEq α] [Fintype α] where
  size : ℕ
  tree : Fin size → Tree α
  weight : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  valid : ∀ i, Valid (tree i)
  full : ∀ i, leaves (tree i) = Finset.univ

def Law.expect (P : Law α) (f : Tree α → ℝ) : ℝ :=
  ∑ i, P.weight i * f (P.tree i)

def Law.observe (P : Law α) (w : (α → Bool) → ℝ)
    (f : (α → Bool) → Tree α → ℝ) : ℝ :=
  ∑ keep, w keep * P.expect (fun t => f keep (restrict keep t))

def Identifiable (C : Finset α) (w : (α → Bool) → ℝ) : Prop :=
  ∀ P Q : Law α, (∀ f, P.observe w f = Q.observe w f) →
    P.expect (fun t => indicator (Clade C t)) =
      Q.expect (fun t => indicator (Clade C t))

end Laws

section
variable {α : Type u} [DecidableEq α]
theorem restrict_bicomb_flip (c d : List α) (b keep : α → Bool)
    (x : α) (hx : keep x = false) :
    restrict keep (bicomb c d (flip x b)) = restrict keep (bicomb c d b) := by
  sorry
end

section
variable {α : Type u} [DecidableEq α]
theorem bicomb_clade_rule (c d : List α) (b : α → Bool)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d) :
    Clade c.toFinset (bicomb c d b) ↔
      ((∀ x ∈ c, b x = true) ∧ (∀ x ∈ d, b x = false)) ∨
      (∀ x ∈ c, b x = false) := by
  sorry
end

section
variable {α : Type u} [DecidableEq α] [Fintype α]
theorem proper_restrictions_equal (c d : List α) (keep : α → Bool)
    (x : α) (hx : keep x = false) (s : ℝ) (f : Tree α → ℝ) :
    maskExpectation s (fun b => f (restrict keep (bicomb c d b))) =
      maskExpectation (-s) (fun b => f (restrict keep (bicomb c d b))) := by
  sorry
end

section
variable {α : Type u} [DecidableEq α] [Fintype α]
theorem clade_gap (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    cladeProbability c d (sign (targetMask c.toFinset)) -
      cladeProbability c d (-sign (targetMask c.toFinset)) = 2 / denominator α := by
  sorry
end

section
variable {α : Type u} [DecidableEq α] [Fintype α]
theorem complete_coverage_iff (c d : List α)
    (hn : (c ++ d).Nodup) (hc : 2 ≤ c.toFinset.card) (hd : d ≠ [])
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (w : (α → Bool) → ℝ) :
    Identifiable c.toFinset w ↔ w (fun _ => true) ≠ 0 := by
  sorry
end

section
theorem majority_low_bound (m : ℕ) (hm : 0 < m) (p ε : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hε : 0 < ε) (hsep : p ≤ 1/2-ε) :
    majoritySupport m p ≤ 1/(4*m*ε^2) := by
  sorry
end

section
theorem majority_high_bound (m : ℕ) (hm : 0 < m) (p ε : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hε : 0 < ε) (hsep : 1/2+ε ≤ p) :
    1-majoritySupport m p ≤ 1/(4*m*ε^2) := by
  sorry
end

section
variable {α : Type u} [DecidableEq α] [Fintype α]
theorem centered_witness (c d : List α)
    (hn : (c ++ d).Nodup) (hc : 2 ≤ c.toFinset.card) (hd : d ≠ [])
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (w : (α → Bool) → ℝ)
    (hw : w (fun _ => true) = 0) :
    ∃ P Q : Law α,
      (∀ f, P.observe w f = Q.observe w f) ∧
      P.expect (fun t => indicator (Clade c.toFinset t)) =
        1/2+1/(2*denominator α) ∧
      Q.expect (fun t => indicator (Clade c.toFinset t)) =
        1/2-1/(2*denominator α) := by
  sorry
end

section
theorem bootstrap_separation (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (hp : 0 ≤ 1/2-ε ∧ 1/2+ε ≤ 1) :
    majoritySupport m (1/2+ε) - majoritySupport m (1/2-ε) ≥
      1-1/(2*m*ε^2) := by
  sorry
end

end CompleteCoverageChallenge
