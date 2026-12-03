import Mathlib

open scoped BigOperators Matrix
namespace NonstationaryPlacement

abbrev Table (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def UnitTable {k : ℕ} (A : Table k) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∑ i, ∑ j, A i j) = 1

noncomputable def scaledDet {k : ℕ} (A : Table k) : ℝ :=
  (k : ℝ)^k * |A.det|

noncomputable def l1 {k : ℕ} (A : Table k) : ℝ :=
  ∑ i, ∑ j, |A i j|

noncomputable def detLip (k : ℕ) : ℝ :=
  (k : ℝ)^k / ((k - 1 : ℕ) : ℝ)^(k - 1)

noncomputable def normDet {k : ℕ} (A : Table k) (p q : Fin k → ℝ) : ℝ :=
  |A.det| / Real.sqrt ((∏ i, p i) * (∏ i, q i))

noncomputable def inverseMarginal {k : ℕ} (p : Fin k → ℝ) : Table k :=
  Matrix.diagonal (fun i => (p i)⁻¹)

structure Interval where
  lower : ℝ
  upper : ℝ

def Interval.Contains (I : Interval) (x : ℝ) : Prop :=
  I.lower ≤ x ∧ x ≤ I.upper

noncomputable def detInterval (observed radius : ℝ) : Interval :=
  ⟨max 0 (observed - radius), min 1 (observed + radius)⟩

noncomputable def Interval.product (I J : Interval) : Interval :=
  ⟨I.lower * J.lower, I.upper * J.upper⟩

/-- Finite stored hierarchy of candidate sets. The children partition their parent. -/
structure Index (E N : Type*) [DecidableEq E] where
  candidates : N → Finset E
  child : N → Fin 3 → Option N
  partition : ∀ n e, e ∈ candidates n ↔
    (∃ i m, child n i = some m ∧ e ∈ candidates m) ∨
      ((∀ j, child n j = none) ∧ e ∈ candidates n)
  disjoint : ∀ n i j a b, i ≠ j → child n i = some a → child n j = some b →
    Disjoint (candidates a) (candidates b)

variable {E N : Type*} [DecidableEq E]

def Certified (tree : Index E N) (I : N → Fin 3 → Interval) (n : N) (i : Fin 3) : Prop :=
  (tree.child n i).isSome ∧
    ∀ j, j ≠ i → (tree.child n j).isSome → (I n j).upper < (I n i).lower

/-- A finite descent that halts on missing children, uncertified splits or exhaustion. -/
def descend (tree : Index E N) (choose : N → Option (Fin 3)) : ℕ → N → N
  | 0, n => n
  | fuel + 1, n =>
    match (choose n).bind (tree.child n) with
    | none => n
    | some m => descend tree choose fuel m

structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : (∑ x, mass x) = 1

variable {X : Type*} [Fintype X]

noncomputable def Law.event [DecidableEq X] (p : Law X) (s : Finset X) : ℝ :=
  ∑ x ∈ s, p.mass x

noncomputable def lawTV (p q : Law X) : ℝ :=
  (∑ x, |p.mass x - q.mass x|) / 2

end NonstationaryPlacement
