module
public import Mathlib
@[expose] public noncomputable section

namespace B2Max

mutual
  inductive Tree where
    | leaf
    | node (children : Forest)
    deriving DecidableEq
  inductive Forest where
    | nil
    | cons (t : Tree) (rest : Forest)
    deriving DecidableEq
end

def Forest.items : Forest → List Tree
  | .nil => []
  | .cons t f => t :: f.items

mutual
  def valid (binary : Bool) : Tree → Prop
    | .leaf => True
    | .node f => 2 ≤ f.items.length ∧ (binary = true → f.items.length = 2) ∧ validF binary f
  def validF (binary : Bool) : Forest → Prop
    | .nil => True
    | .cons t f => valid binary t ∧ validF binary f
end

mutual
  def leaves : Tree → ℕ
    | .leaf => 1
    | .node f => leavesF f
  def leavesF : Forest → ℕ
    | .nil => 0
    | .cons t f => leaves t + leavesF f
end

mutual
  def height : Tree → ℕ
    | .leaf => 0
    | .node f => heightF f + 1
  def heightF : Forest → ℕ
    | .nil => 0
    | .cons t f => max (height t) (heightF f)
end

mutual
  def denoms : Tree → List ℕ
    | .leaf => [1]
    | .node f => (denomsF f).map (fun u => f.items.length * u)
  def denomsF : Forest → List ℕ
    | .nil => []
    | .cons t f => denoms t ++ denomsF f
end

def probabilityMass (ds : List ℕ) : ℝ :=
  (ds.map (fun a => ((a : ℝ)⁻¹))).sum

def Forest.stars : ℕ → Forest
  | 0 => .nil
  | n + 1 => .cons .leaf (.stars n)

def Forest.repeatTree (t : Tree) : ℕ → Forest
  | 0 => .nil
  | n+1 => .cons t (repeatTree t n)

def levelTree : List ℕ → Tree
  | [] => .leaf
  | d :: ds => .node (Forest.repeatTree (levelTree ds) d)

def entropy (t : Tree) : ℝ :=
  ((denoms t).map (fun a : ℕ => Real.log a / ((a : ℝ) * Real.log 2))).sum

mutual
  def same : Tree → Prop
    | .leaf => True
    | .node f => (∀ t ∈ f.items, leaves t * f.items.length = leavesF f) ∧ sameF f
  def sameF : Forest → Prop
    | .nil => True
    | .cons t f => same t ∧ sameF f
end

def encodeList : List ℕ → ℕ
  | [] => 0
  | a :: as => 1 + Nat.pair a (encodeList as)

mutual
  def code : Tree → ℕ
    | .leaf => 0
    | .node f => 1 + encodeList ((codeF f).mergeSort (· ≤ ·))
  def codeF : Forest → List ℕ
    | .nil => []
    | .cons t f => code t :: codeF f
end

inductive Iso : Tree → Tree → Prop where
  | leaf : Iso .leaf .leaf
  | node {f g : Forest} (perm : Fin f.items.length ≃ Fin g.items.length)
      (children : ∀ i, Iso (f.items.get i) (g.items.get (perm i))) : Iso (.node f) (.node g)

def IsMax (binary : Bool) (n : ℕ) (t : Tree) :=
  valid binary t ∧ leaves t = n ∧ ∀ u, valid binary u → leaves u = n → entropy u ≤ entropy t

def maxCodes (binary : Bool) (n : ℕ) : Set ℕ := {c | ∃ t, IsMax binary n t ∧ code t = c}

def count (binary : Bool) (n : ℕ) := (maxCodes binary n).ncard

def countLE (n H : ℕ) :=
  ({c : ℕ | ∃ t, IsMax false n t ∧ code t = c ∧ height t ≤ H} : Set ℕ).ncard

def divisorSum (a : ℕ → ℕ) (n : ℕ) :=
  ∑ d ∈ n.divisors.filter (2 ≤ ·), Nat.choose (a (n/d) + d - 1) d

-- Compressed-depth matrix conventions from the companion Sackin count (PR #602).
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

end B2Max
