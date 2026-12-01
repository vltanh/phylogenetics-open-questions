module
public import Mathlib
public noncomputable section

namespace SackinOrbits

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def Tree.sackin : Tree → ℕ
  | .leaf => 0
  | .fork a b => a.sackin + b.sackin + a.leaves + b.leaves

def Tree.code : Tree → ℕ
  | .leaf => 0
  | .fork a b => 1 + Nat.pair (min a.code b.code) (max a.code b.code)

inductive Iso : Tree → Tree → Prop where
  | leaf : Iso .leaf .leaf
  | direct {a b c d} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | swap {a b c d} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

def minCodes (n : ℕ) : Set ℕ :=
  {c | ∃ t : Tree, t.code = c ∧ t.leaves = n ∧
          ∀ u : Tree, u.leaves = n → t.sackin ≤ u.sackin}

abbrev Word (h : ℕ) := Fin h → Bool

def prefixLength {h : ℕ} (x y : Word h) : ℕ := by
  classical
  exact (Finset.univ.filter (fun t : Fin h => ∀ i : Fin h, i ≤ t → x i = y i)).card

def markOrbit {h : ℕ} (s : Finset (Word h)) : Set (Finset (Word h)) :=
  {t | ∃ f : Equiv.Perm (Word h),
         (∀ x y, prefixLength (f x) (f y) = prefixLength x y) ∧ s.map f.toEmbedding = t}

def orbitCount (h j : ℕ) : ℕ :=
  ({o : Set (Finset (Word h)) | ∃ s : Finset (Word h), s.card = j ∧ markOrbit s = o} : Set _).ncard

abbrev Depths (j r : ℕ) := Fin j → Fin j → Fin (r + 1)

def binaryTriple (a b c : ℕ) : Prop :=
  (a = b ∧ b < c) ∨ (a = c ∧ c < b) ∨ (b = c ∧ c < a)

def admissible {j r : ℕ} (m : Depths j r) : Prop :=
  (∀ i l, m i l = m l i) ∧
  (∀ i l, (m i l).val = r ↔ i = l) ∧
  (∀ q : Fin r, ∃ i l, i ≠ l ∧ (m i l).val = q.val) ∧
  (∀ i l t, i ≠ l → l ≠ t → i ≠ t →
     binaryTriple (m i l).val (m i t).val (m l t).val)

def coefficient (j r : ℕ) : ℕ := by
  classical
  exact (∑ p : Equiv.Perm (Fin j),
    (Finset.univ.filter (fun m : Depths j r =>
      admissible m ∧ ∀ i l, m (p i) (p l) = m i l)).card) / j.factorial

def closed (h j : ℕ) : ℕ :=
  if j = 0 then 1 else ∑ r ∈ Finset.range j, coefficient j r * Nat.choose h r

def offset (n : ℕ) : ℕ :=
  let N := 2 ^ n.log2
  min (n - N) (2*N - n)

def rowSum (h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2^h), (minCodes (2^h+j+1)).ncard

end SackinOrbits

namespace SackinOrbitsChallenge
open SackinOrbits

theorem code_iff_iso (a b : Tree) : a.code = b.code ↔ Iso a b := by
  sorry

theorem minimizers_as_marks (n : ℕ) (hn : 0 < n) :
    (minCodes n).ncard = orbitCount n.log2 (offset n) := by
  sorry

theorem complement (h j : ℕ) (hj : j ≤ 2^h) :
    orbitCount h j = orbitCount h (2^h-j) := by
  sorry

theorem marked_depth_formula (h j : ℕ) : orbitCount h j = closed h j := by
  sorry

theorem sackin_count (n : ℕ) (hn : 0 < n) :
    (minCodes n).ncard = closed n.log2 (offset n) := by
  sorry

theorem top_positive (j : ℕ) (hj : 0 < j) : 0 < coefficient j (j-1) := by
  sorry

theorem product_row (h j : ℕ) :
    2 * orbitCount (h+1) j =
      (∑ i ∈ Finset.range (j+1), orbitCount h i * orbitCount h (j-i)) +
      (if 2 ∣ j then orbitCount h (j/2) else 0) := by
  sorry

theorem newton_difference (j r : ℕ) (hj : 0 < j) (hr : r < j) :
    (coefficient j r : ℤ) = ∑ i ∈ Finset.range (r+1),
      (-1 : ℤ)^(r-i) * (Nat.choose r i : ℤ) * (orbitCount i j : ℤ) := by
  sorry

theorem first_columns (h : ℕ) :
    orbitCount h 2 = h ∧ orbitCount h 3 = Nat.choose h 2 ∧
    orbitCount h 4 = Nat.choose h 2 + 2 * Nat.choose h 3 ∧
    orbitCount h 5 = 3 * Nat.choose h 3 + 5 * Nat.choose h 4 := by
  sorry

theorem row_sums (h : ℕ) : rowSum 0 = 1 ∧
    2 * rowSum (h+1) = rowSum h * (rowSum h + 3) := by
  sorry

end SackinOrbitsChallenge
