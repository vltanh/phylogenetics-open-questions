import Mathlib

/-!
Concrete binary tree shapes, subtree-capacity labelings and Catalan compositions.
Disanto--Rosenberg (2019), Corollary 7, identifies the labelings with compact
coalescent histories. The classical Catalan number is represented here by its
prefix-composition model; its binomial closed form is background, not an axiom.
-/
namespace CompactExtrema

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq, Repr

@[simp] def Shape.size : Shape → ℕ
  | .leaf => 0
  | .node a b => a.size + b.size + 1

/-- The internal-node skeleton is a chain. -/
def Caterpillar : Shape → Prop
  | .leaf => True
  | .node a b => (a = .leaf ∧ Caterpillar b) ∨ (b = .leaf ∧ Caterpillar a)

/-- Sum of the `len` postorder coordinates starting at `off`. -/
def mass (x : ℕ → ℕ) (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => mass x off len + x (off + len)

/-- Every completed subtree has at most one event per internal node. -/
def Constraints : Shape → (ℕ → ℕ) → ℕ → Prop
  | .leaf, _, _ => True
  | .node a b, x, off =>
      Constraints a x off ∧ Constraints b x (off + a.size) ∧
        mass x off (a.size + b.size + 1) ≤ a.size + b.size + 1

/-- A cherry whose internal node has the given postorder coordinate. -/
def Cherry : Shape → ℕ → Prop
  | .leaf, _ => False
  | .node a b, j =>
      (a = .leaf ∧ b = .leaf ∧ j = 0) ∨ Cherry a j ∨
        ∃ k, Cherry b k ∧ j = a.size + k

abbrev Labels (n : ℕ) := Fin n → Fin (n + 1)

def read {n : ℕ} (x : Labels n) (i : ℕ) : ℕ :=
  if hi : i < n then (x ⟨i, hi⟩).val else 0

def PrefixBound (x : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k, k ≤ n → mass x 0 k ≤ k

noncomputable def catalanLabels (n : ℕ) : Finset (Labels n) := by
  classical
  exact Finset.univ.filter (fun x => mass (read x) 0 n = n ∧ PrefixBound (read x) n)

/-- The Catalan number, in its standard prefix-composition representation. -/
noncomputable def catalanCount (n : ℕ) : ℕ := (catalanLabels n).card

noncomputable def compactLabels (t : Shape) : Finset (Labels t.size) := by
  classical
  exact Finset.univ.filter
    (fun x => mass (read x) 0 t.size = t.size ∧ Constraints t (read x) 0)

noncomputable def compactCount (t : Shape) : ℕ := (compactLabels t).card

def spine : ℕ → Shape
  | 0 => .leaf
  | n + 1 => .node .leaf (spine n)

/-- A point mass; used to give an explicit missing Catalan labeling. -/
def pulse (j w i : ℕ) : ℕ := if i = j then w else 0

def missing (n j i : ℕ) : ℕ :=
  pulse j (j + 1) i + pulse (n - 1) (n - (j + 1)) i

/-- Insert coordinates zero and two at positions zero and j. -/
def inflate (j : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = j then 2 else
    if i < j then x (i - 1) else x (i - 2)

/-- A balanced four-leaf core with k successive pendant leaves above it. -/
def broom : ℕ → Shape
  | 0 => .node (.node .leaf .leaf) (.node .leaf .leaf)
  | k + 1 => .node .leaf (broom k)

end CompactExtrema

namespace CompactExtremaChallenge

open CompactExtrema

theorem compact_count_le (t : Shape) : compactCount t ≤ catalanCount t.size := by
  sorry

theorem compact_count_eq_iff (t : Shape) :
    compactCount t = catalanCount t.size ↔ Caterpillar t := by
  sorry

theorem maximum_compact_count (n : ℕ) :
    IsGreatest {k : ℕ | ∃ t : Shape, t.size = n ∧ compactCount t = k}
      (catalanCount n) := by
  sorry

theorem noncaterpillar_gap (t : Shape) (ht : ¬ Caterpillar t) :
    compactCount t + catalanCount (t.size - 2) ≤ catalanCount t.size := by
  sorry

theorem broom_attains_gap (k : ℕ) :
    compactCount (broom k) + catalanCount (k + 1) = catalanCount (k + 3) := by
  sorry

theorem maximum_noncaterpillar_count (k : ℕ) :
    IsGreatest {m : ℕ | ∃ t : Shape, t.size = k + 3 ∧
      ¬ Caterpillar t ∧ compactCount t = m}
      (catalanCount (k + 3) - catalanCount (k + 1)) := by
  sorry

end CompactExtremaChallenge
