module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace AlignmentFields

abbrev PairColumn := Bool × Bool
abbrev Column (r : ℕ) := Fin (r + 1) → Bool
abbrev PairPath := List PairColumn
abbrev MultiplePath (r : ℕ) := List (Column r)

def pairCount (p : PairPath) (left : Bool) : ℕ :=
  p.countP (fun c => if left then c.1 else c.2)

def wordsOfLength (α : Type*) [Fintype α] [DecidableEq α] :
    ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => (Finset.univ : Finset α).biUnion
      (fun c => (wordsOfLength α k).image (List.cons c))

def wordsUpTo (α : Type*) [Fintype α] [DecidableEq α] (K : ℕ) : Finset (List α) :=
  (Finset.range (K + 1)).biUnion (wordsOfLength α)

def pairPaths (m n : ℕ) : Finset PairPath :=
  (wordsUpTo PairColumn (m + n)).filter
    (fun p => pairCount p true = m ∧ pairCount p false = n ∧
      (false, false) ∉ p)

noncomputable def multiplePaths (m : ℕ) {r : ℕ} (n : Fin r → ℕ) : Finset (MultiplePath r) := by
  classical
  exact (wordsUpTo (Column r) (m + ∑ i, n i)).filter
    (fun p => p.countP (fun c => c 0) = m ∧
      (∀ i : Fin r, p.countP (fun c => c i.succ) = n i) ∧
      (∀ c ∈ p, ∃ i, c i = true))

def project {r : ℕ} (p : MultiplePath r) (i j : Fin (r + 1)) : PairPath :=
  (p.map (fun c => (c i, c j))).filter (fun c => c.1 || c.2)

def centerTuple {r : ℕ} (p : MultiplePath r) : Fin r → PairPath :=
  fun i => project p 0 i.succ

def privateCount (p : PairPath) (slot : ℕ) : ℕ :=
  (List.range p.length).countP (fun k =>
    (p[k]? == some (false, true)) && (pairCount (p.take k) true == slot))

def matchIndex (p : PairPath) (slot : ℕ) : Option ℕ :=
  ((List.range p.length).find? (fun k =>
    (p[k]? == some (true, true)) && (pairCount (p.take k) true == slot))).map
      (fun k => pairCount (p.take k) false)

def lift {r : ℕ} (m : ℕ) (paths : Fin r → PairPath) : MultiplePath r :=
  (List.range (m + 1)).flatMap (fun s =>
    (List.ofFn (fun i : Fin r =>
      List.replicate (privateCount (paths i) s) (fun j : Fin (r + 1) => j == i.succ))).flatten ++
      if s < m then [Fin.cases true (fun i => (matchIndex (paths i) s).isSome)] else [])

abbrev RowPath {r : ℕ} (m : ℕ) (n : Fin r → ℕ) (i : Fin r) :=
  ↥(pairPaths m (n i))

abbrev RowTuple {r : ℕ} (m : ℕ) (n : Fin r → ℕ) := (i : Fin r) → RowPath m n i

def slotValue {r m : ℕ} {n : Fin r → ℕ} {i : Fin r}
    (p : RowPath m n i) (s : Fin m) : Option (Fin (n i)) :=
  (matchIndex p.val s.val).bind (fun k => if h : k < n i then some ⟨k, h⟩ else none)

structure Scores (r : ℕ) where
  matched : Fin (r + 1) → Fin (r + 1) → ℕ → ℕ → ℝ
  gapRun : Fin (r + 1) → Fin (r + 1) → Bool → ℕ → ℕ → ℕ → ℝ
  match_pos : ∀ i j a b, 0 < matched i j a b
  gap_pos : ∀ i j orient a b length, 0 < gapRun i j orient a b length
  match_reverse : ∀ i j a b, matched i j a b = matched j i b a

def matchProduct {r : ℕ} (w : Scores r) (i j : Fin (r + 1)) (p : PairPath) : ℝ :=
  ((List.range p.length).map (fun k =>
    if p[k]? = some (true, true) then w.matched i j
      (pairCount (p.take k) true) (pairCount (p.take k) false) else 1)).prod

def gapProduct {r : ℕ} (w : Scores r) (i j : Fin (r + 1)) (p : PairPath) : ℝ :=
  ((List.range p.length).map (fun k =>
    let c := (p[k]?).getD (true, true)
    if c.1 ≠ c.2 ∧ (k = 0 ∨ p[k - 1]? ≠ some c) then
      w.gapRun i j c.1 (pairCount (p.take k) true) (pairCount (p.take k) false)
        (((p.drop k).takeWhile fun a => a == c).length)
    else 1)).prod

def centerWeight {r m : ℕ} {n : Fin r → ℕ} (w : Scores r) {i : Fin r}
    (p : RowPath m n i) : ℝ :=
  matchProduct w 0 i.succ p.val * gapProduct w 0 i.succ p.val

noncomputable def interaction {r : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (i j : Fin r) (a : Option (Fin (n i))) (b : Option (Fin (n j))) : ℝ :=
  match a, b with
  | some x, some y => Real.log (w.matched i.succ j.succ x.val y.val)
  | _, _ => 0

noncomputable def coupling {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (p : RowTuple m n) : ℝ :=
  ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), ∑ s : Fin m,
    interaction w i j (slotValue (p i) s) (slotValue (p j) s)

noncomputable def fullPartition {r m : ℕ} {n : Fin r → ℕ} (w : Scores r) : ℝ := by
  classical
  exact ∑ path ∈ multiplePaths m n,
    ∏ i : Fin (r + 1), ∏ j ∈ Finset.univ.filter (i < ·),
      matchProduct w i j (project path i j) * gapProduct w i j (project path i j)

structure RowLaws {r : ℕ} (m : ℕ) (n : Fin r → ℕ) where
  prob : (i : Fin r) → RowPath m n i → ℝ
  nonneg : ∀ i p, 0 ≤ prob i p
  total : ∀ i, ∑ p, prob i p = 1

noncomputable def totalVariation {r m : ℕ} {n : Fin r → ℕ} (q q' : RowLaws m n) (i : Fin r) : ℝ :=
  (∑ p, |q.prob i p - q'.prob i p|) / 2

noncomputable def logField {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q : RowLaws m n) (i : Fin r) (p : RowPath m n i) : ℝ :=
  ∑ s : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ z : RowPath m n j,
    q.prob j z * interaction w i j (slotValue p s) (slotValue z s)

noncomputable def arithSlot {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q : RowLaws m n) (i : Fin r) (s : Fin m) (x : Fin (n i)) : ℝ :=
  (w.matched i.succ 0 x.val s.val +
    ∑ j ∈ Finset.univ.erase i, ∑ z : RowPath m n j,
      q.prob j z * Real.exp (interaction w i j (some x) (slotValue z s))) / (r : ℝ)

noncomputable def logUnnormalized {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q : RowLaws m n) (i : Fin r) (p : RowPath m n i) : ℝ :=
  centerWeight w p * Real.exp (logField w q i p)

noncomputable def arithUnnormalized {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q : RowLaws m n) (i : Fin r) (p : RowPath m n i) : ℝ :=
  gapProduct w 0 i.succ p.val *
    ∏ s : Fin m, ((slotValue p s).map (arithSlot w q i s)).getD 1

noncomputable def normalize {r m : ℕ} {n : Fin r → ℕ}
    (row : (i : Fin r) → RowPath m n i → ℝ) (i : Fin r) (p : RowPath m n i) : ℝ :=
  row i p / ∑ z, row i z

noncomputable def objective {r m : ℕ} {n : Fin r → ℕ}
    (w : Scores r) (q : RowLaws m n) : ℝ := by
  classical
  exact
    (∑ p : RowTuple m n, (∏ i, q.prob i (p i)) * coupling w p) +
      ∑ i : Fin r, ∑ p : RowPath m n i,
        q.prob i p * (Real.log (centerWeight w p) - Real.log (q.prob i p))

def rowChanged {r m : ℕ} {n : Fin r → ℕ} (q q' : RowLaws m n) (i : Fin r) : Prop :=
  ∀ j, j ≠ i → q.prob j = q'.prob j

def oscillatorBounds {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (d : Fin r → Fin r → Fin m → ℝ) : Prop :=
  (∀ i j s, 0 ≤ d i j s ∧ d i j s = d j i s) ∧
    ∀ i j s (a a' : Option (Fin (n i))) (b b' : Option (Fin (n j))), i ≠ j →
      |interaction (n := n) w i j a b - interaction (n := n) w i j a' b'| ≤ d i j s

def interactionBudget {r m : ℕ} (d : Fin r → Fin r → Fin m → ℝ) (i : Fin r) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∑ s, d i j s

noncomputable def pairConstant {r : ℕ} (n : Fin r → ℕ)
    (count : ℕ → ℕ → ℕ) (bound : Fin r → Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (i < ·), (count (n i) (n j) : ℝ) * bound i j

end AlignmentFields
