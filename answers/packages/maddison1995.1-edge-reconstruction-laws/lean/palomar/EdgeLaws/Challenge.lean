import Mathlib

/-! Finite, explicit tree and history model. No claim is assumed in a structure. -/
namespace EdgeLawsChallenge
open scoped BigOperators
noncomputable section

universe u

def minimum {I : Type*} [Fintype I] [Nonempty I] (f : I → ℕ) : ℕ :=
  (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

abbrev Signature (K : Type*) := ℕ × (K → ℕ)

def normalize {K : Type*} [Fintype K] [Nonempty K]
    (B : ℕ) (v : K → ℕ) : Signature K :=
  (minimum v, fun a => min (B + 1) (v a - minimum v))

def shift {K : Type*} (k : ℕ) (s : Signature K) : Signature K :=
  (k + s.1, s.2)

def message {K : Type*} [Fintype K] [Nonempty K]
    (s : Signature K) (c : K → K → ℕ) (a : K) : ℕ :=
  minimum (fun b => s.2 b + c a b)

def mergeUnary {K : Type*} [Fintype K] [Nonempty K]
    (B : ℕ) (c : K → K → ℕ) (s : Signature K) : Signature K :=
  shift s.1 (normalize B (message s c))

def mergeBinary {K : Type*} [Fintype K] [Nonempty K]
    (B : ℕ) (c d : K → K → ℕ) (s t : Signature K) : Signature K :=
  shift (s.1 + t.1) (normalize B (fun a => message s c a + message t d a))

inductive Tree (K : Type*) where
  | tip (factor : K → ℝ)
  | unary (factor : K → ℝ) (transition : K → K → ℝ)
      (cost : K → K → ℕ) (child : Tree K)
  | fork (factor : K → ℝ) (transitionL : K → K → ℝ)
      (costL : K → K → ℕ) (left : Tree K)
      (transitionR : K → K → ℝ) (costR : K → K → ℕ) (right : Tree K)

abbrev Data {K : Type*} : Tree K → Type _
  | .tip _ => K
  | .unary _ _ _ t => Data t
  | .fork _ _ _ l _ _ r => Data l × Data r

abbrev Tail {K : Type u} : Tree K → Type u
  | .tip _ => PUnit
  | .unary _ _ _ t => K × Tail t
  | .fork _ _ _ l _ _ r => (K × Tail l) × (K × Tail r)

abbrev Assignment {K : Type*} (t : Tree K) := K × Tail t

instance tailFintype {K : Type u} [Fintype K] : (t : Tree K) → Fintype (Tail t)
  | .tip _ => inferInstanceAs (Fintype (PUnit : Type u))
  | .unary _ _ _ t => by
      letI := tailFintype t
      exact inferInstanceAs (Fintype (K × Tail t))
  | .fork _ _ _ l _ _ r => by
      letI := tailFintype l
      letI := tailFintype r
      exact inferInstanceAs (Fintype ((K × Tail l) × (K × Tail r)))

instance tailNonempty {K : Type u} [Nonempty K] : (t : Tree K) → Nonempty (Tail t)
  | .tip _ => inferInstanceAs (Nonempty (PUnit : Type u))
  | .unary _ _ _ t => by
      letI := tailNonempty t
      exact inferInstanceAs (Nonempty (K × Tail t))
  | .fork _ _ _ l _ _ r => by
      letI := tailNonempty l
      letI := tailNonempty r
      exact inferInstanceAs (Nonempty ((K × Tail l) × (K × Tail r)))

def observations {K : Type*} : (t : Tree K) → Assignment t → Data t
  | .tip _, h => h.1
  | .unary _ _ _ t, h => observations t h.2
  | .fork _ _ _ l _ _ r, h =>
      (observations l h.2.1, observations r h.2.2)

def rawCost {K : Type*} [DecidableEq K] (B : ℕ) :
    (t : Tree K) → Data t → Assignment t → ℕ
  | .tip _, d, h => if h.1 = (show K from d) then 0 else B + 1
  | .unary _ _ c t, d, h => rawCost B t d h.2 + c h.1 h.2.1
  | .fork _ _ c l _ d r, obs, h =>
      (rawCost B l obs.1 h.2.1 + c h.1 h.2.1.1) +
      (rawCost B r obs.2 h.2.2 + d h.1 h.2.2.1)

def repair {K : Type*} : (t : Tree K) → Data t → Assignment t → Assignment t
  | .tip _, d, _ => (d, PUnit.unit)
  | .unary _ _ _ t, d, h => (h.1, repair t d h.2)
  | .fork _ _ _ l _ _ r, d, h =>
      (h.1, (repair l d.1 h.2.1, repair r d.2 h.2.2))

def errors {K : Type*} [DecidableEq K] : (t : Tree K) → Data t → Assignment t → ℕ
  | .tip _, d, h => if h.1 = (show K from d) then 0 else 1
  | .unary _ _ _ t, d, h => errors t d h.2
  | .fork _ _ _ l _ _ r, d, h => errors l d.1 h.2.1 + errors r d.2 h.2.2

def rootChanged {K : Type*} [DecidableEq K] (t : Tree K)
    (d : Data t) (h : Assignment t) : ℕ := if (repair t d h).1 = h.1 then 0 else 1

def globalCost {K : Type*} [DecidableEq K] (B : ℕ) (l r : Tree K)
    (d : Data l) (e : Data r) (c : K → K → ℕ)
    (h : Assignment l × Assignment r) : ℕ :=
  rawCost B l d h.1 + rawCost B r e h.2 + c h.1.1 h.2.1

def hardMinimum {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (d : Data l) (e : Data r) (c : K → K → ℕ) : ℕ :=
  minimum (fun h : Assignment l × Assignment r =>
    globalCost B l r d e c (repair l d h.1, repair r e h.2))

def hardOptimalPairs {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (d : Data l) (e : Data r) (c : K → K → ℕ) : Finset (K × K) := by
  classical
  exact Finset.univ.filter (fun p => ∃ h : Assignment l × Assignment r,
    (h.1.1, h.2.1) = p ∧ observations l h.1 = d ∧ observations r h.2 = e ∧
      globalCost B l r d e c h = hardMinimum B l r d e c)

def costVector {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (t : Tree K) (d : Data t) (a : K) : ℕ :=
  minimum (fun tail : Tail t => rawCost B t d (a, tail))

def Bounded {K : Type*} (B : ℕ) : Tree K → Prop
  | .tip _ => True
  | .unary _ _ c t => (∀ a b, c a b ≤ B) ∧ Bounded B t
  | .fork _ _ c l _ d r =>
      (∀ a b, c a b ≤ B) ∧ Bounded B l ∧
      (∀ a b, d a b ≤ B) ∧ Bounded B r

def compute {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) : (t : Tree K) → Data t → Signature K
  | .tip _, d => normalize B (fun a => if a = (show K from d) then 0 else B + 1)
  | .unary _ _ c t, d => mergeUnary B c (compute B t d)
  | .fork _ _ c l _ d r, obs =>
      mergeBinary B c d (compute B l obs.1) (compute B r obs.2)

abbrev Dist (I : Type*) := I →₀ ℝ

def combine {I J S : Type*} (f : I → J → S) (p : Dist I) (q : Dist J) : Dist S :=
  p.sum fun i x => q.sum fun j y => Finsupp.single (f i j) (x * y)

def histories {K : Type*} [Fintype K] :
    (t : Tree K) → K → Dist (Assignment t)
  | .tip f, a => Finsupp.single (a, PUnit.unit) (f a)
  | .unary f P _ t, a =>
      ∑ b, (f a * P a b) •
        (histories t b).mapDomain (fun h => (a, h))
  | .fork f P _ l Q _ r, a =>
      ∑ b, ∑ c, (f a * P a b * Q a c) •
        combine (fun h k => (a, (h, k))) (histories l b) (histories r c)

def table {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) : (t : Tree K) → K → Dist (Signature K)
  | .tip f, a => Finsupp.single (compute B (.tip f) a) (f a)
  | .unary f P c t, a =>
      ∑ b, (f a * P a b) •
        (table B t b).mapDomain (mergeUnary B c)
  | .fork f P c l Q d r, a =>
      ∑ b, ∑ z, (f a * P a b * Q a z) •
        combine (mergeBinary B c d) (table B l b) (table B r z)

def pairCost {K : Type*} (c : K → K → ℕ) (l r : K → ℕ) (p : K × K) : ℕ :=
  l p.1 + r p.2 + c p.1 p.2

def pairSet {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (c : K → K → ℕ) (l r : K → ℕ) : Finset (K × K) :=
  Finset.univ.filter (fun p => pairCost c l r p = minimum (pairCost c l r))

def edgeSummary {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (c : K → K → ℕ) (l r : Signature K) : ℕ × Finset (K × K) :=
  (l.1 + r.1 + minimum (pairCost c l.2 r.2), pairSet c l.2 r.2)

def edgeLaw {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (P : K → K → ℝ) (c : K → K → ℕ) :
    Dist (K × K × (ℕ × Finset (K × K))) :=
  ∑ a, ∑ b, P a b • combine (fun s t => (a, b, edgeSummary c s t))
    (table B l a) (table B r b)

def exhaustiveEdgeLaw {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (P : K → K → ℝ) (c : K → K → ℕ) :
    Dist (K × K × (ℕ × Finset (K × K))) :=
  ∑ a, ∑ b, P a b • combine (fun h k => (a, b,
    (minimum (pairCost c (costVector B l (observations l h))
       (costVector B r (observations r k))),
     pairSet c (costVector B l (observations l h))
       (costVector B r (observations r k)))))
    (histories l a) (histories r b)

def hardExhaustiveEdgeLaw {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (P : K → K → ℝ) (c : K → K → ℕ) :
    Dist (K × K × (ℕ × Finset (K × K))) :=
  ∑ a, ∑ b, P a b • combine (fun h k => (a, b,
    (hardMinimum B l r (observations l h) (observations r k) c,
     hardOptimalPairs B l r (observations l h) (observations r k) c)))
    (histories l a) (histories r b)

end
end EdgeLawsChallenge

namespace EdgeLawsChallenge
noncomputable section

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem cap_pair_iff (B x y c m : ℕ) (hm : m ≤ B) :
    min (B + 1) x + min (B + 1) y + c = m ↔ x + y + c = m := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem message_normalize (B : ℕ) (v : K → ℕ) (c : K → K → ℕ)
    (hc : ∀ a b, c a b ≤ B) (a : K) :
    minimum (fun b => v b + c a b) = minimum v + message (normalize B v) c a := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem normalized_edge_exact (B : ℕ) (v w : K → ℕ) (c : K → K → ℕ)
    (hc : ∀ a b, c a b ≤ B) :
    edgeSummary c (normalize B v) (normalize B w) =
      (minimum (pairCost c v w), pairSet c v w) := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem compute_correct (B : ℕ) (t : Tree K) (h : Bounded B t) (obs : Data t) :
    compute B t obs = normalize B (costVector B t obs) := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem repair_observations (t : Tree K) (d : Data t) (h : Assignment t) :
    observations t (repair t d h) = d := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem global_repair_bound (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B)
    (h : Assignment l × Assignment r) :
    globalCost B l r d e c (repair l d h.1, repair r e h.2) +
      errors l d h.1 + errors r e h.2 ≤ globalCost B l r d e c h := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem global_minimizer_feasible (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B)
    (h : Assignment l × Assignment r)
    (hm : globalCost B l r d e c h = minimum (globalCost B l r d e c)) :
    observations l h.1 = d ∧ observations r h.2 = e := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem hard_minimum_eq (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    hardMinimum B l r d e c = minimum (globalCost B l r d e c) := by
  sorry
end

section
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
theorem hard_pairs_eq (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    hardOptimalPairs B l r d e c =
      pairSet c (costVector B l d) (costVector B r e) := by
  sorry
end

section
variable {I J S T U : Type*}
theorem table_correct {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (B : ℕ) (t : Tree K) (a : K) :
    table B t a = (histories t a).mapDomain (fun h => compute B t (observations t h)) := by
  sorry
end

section
variable {I J S T U : Type*}
theorem edge_law_hard_exact {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (B : ℕ) (l r : Tree K) (hl : Bounded B l) (hr : Bounded B r)
    (P : K → K → ℝ) (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    edgeLaw B l r P c = hardExhaustiveEdgeLaw B l r P c := by
  sorry
end

section
variable {I J S T U : Type*}
theorem marked_edge_law_exact {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (B : ℕ) (l r : Tree K) (hl : Bounded B l) (hr : Bounded B r)
    (marks : ℕ → K → K → ℝ) (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    ∀ m, edgeLaw B l r (marks m) c = hardExhaustiveEdgeLaw B l r (marks m) c := by
  sorry
end

end
end EdgeLawsChallenge
