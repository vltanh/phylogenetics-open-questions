module
public import Mathlib
@[expose] public noncomputable section

namespace SackinOrbits

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

def Tree.perfect : ℕ → Tree
  | 0 => .leaf
  | h+1 => .fork (.perfect h) (.perfect h)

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

/-- All leaves have depth h or h+1. At h=0 the tree is a leaf or cherry. -/
def AtLevels : ℕ → Tree → Prop
  | 0, t => t = .leaf ∨ t = .fork .leaf .leaf
  | _ + 1, .leaf => False
  | h + 1, .fork a b => AtLevels h a ∧ AtLevels h b

def minCodes (n : ℕ) : Set ℕ :=
  {c | ∃ t : Tree, t.code = c ∧ t.leaves = n ∧
          ∀ u : Tree, u.leaves = n → t.sackin ≤ u.sackin}

abbrev Word (h : ℕ) := Fin h → Bool

def consWord {h : ℕ} (b : Bool) : Word h ↪ Word (h+1) :=
  ⟨@Fin.cons h (fun _ => Bool) b, @Fin.cons_right_injective h (fun _ => Bool) b⟩

def childMarks {h : ℕ} (b : Bool) (marks : Finset (Word (h+1))) : Finset (Word h) :=
  Finset.univ.filter (fun w => consWord b w ∈ marks)

def markedTree : (h : ℕ) → Finset (Word h) → Tree
  | 0, marks => if marks.card = 0 then .leaf else .fork .leaf .leaf
  | h+1, marks => .fork (markedTree h (childMarks false marks)) (markedTree h (childMarks true marks))

def prefixLength {h : ℕ} (x y : Word h) : ℕ := by
  classical
  exact (Finset.univ.filter (fun t : Fin h => ∀ i : Fin h, i ≤ t → x i = y i)).card

def markOrbit {h : ℕ} (s : Finset (Word h)) : Set (Finset (Word h)) :=
  {t | ∃ f : Equiv.Perm (Word h),
         (∀ x y, prefixLength (f x) (f y) = prefixLength x y) ∧ s.map f.toEmbedding = t}

def markOrbits (h j : ℕ) : Set (Set (Finset (Word h))) :=
  {o | ∃ s : Finset (Word h), s.card = j ∧ markOrbit s = o}

def orbitCount (h j : ℕ) : ℕ := (markOrbits h j).ncard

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
