import Mathlib

/-! Canonical definitions. The norm scope below is the Euclidean operator norm,
not the default entrywise norm on a function-valued matrix. -/
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator

namespace GuaranteeComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def SymmetricZero (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0)

def lowerScale (q : ℝ) : ℝ := 1 - q
def upperScale (q : ℝ) : ℝ := 1 / q - 1

/-- `B` is the off-diagonal part of the true affinity matrix. -/
def AttesonBox (B : Matrix ι ι ℝ) (q : ℝ) (E : Matrix ι ι ℝ) : Prop :=
  SymmetricZero E ∧ ∀ i j,
    -(lowerScale q * B i j) ≤ E i j ∧ E i j ≤ upperScale q * B i j

def StrictAttesonBox (B : Matrix ι ι ℝ) (q : ℝ) (E : Matrix ι ι ℝ) : Prop :=
  SymmetricZero E ∧ ∀ i j, i ≠ j →
    -(lowerScale q * B i j) < E i j ∧ E i j < upperScale q * B i j

def SpectralBall (b : ℝ) (E : Matrix ι ι ℝ) : Prop :=
  SymmetricZero E ∧ ‖E‖ ≤ b

def PositiveAffinity (B E : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 < B i j + E i j ∧ B i j + E i j < 1

def LogAtteson (B : Matrix ι ι ℝ) (q : ℝ) (E : Matrix ι ι ℝ) : Prop :=
  SymmetricZero E ∧ ∀ i j, i ≠ j →
    0 < B i j + E i j ∧
    |Real.log (B i j + E i j) - Real.log (B i j)| ≤ -Real.log q

def innerRadius (q r : ℝ) : ℝ := lowerScale q * r
def outerRadius (B : Matrix ι ι ℝ) (q : ℝ) : ℝ := upperScale q * ‖B‖

def IsOffdiagMinimum (B : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  (∀ i j, i ≠ j → r ≤ B i j) ∧ ∃ i j, i ≠ j ∧ B i j = r

def spike (i j : ι) (s : ℝ) : Matrix ι ι ℝ :=
  fun k l => if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then s else 0

/-- The radius in Jaffe et al., Theorem 4.9, in both parameter regimes. -/
def snjRadius (m : ℕ) (δ ξ : ℝ) : ℝ :=
  if δ ^ 2 ≤ 1 / 2 then
    (1 / 4) * (2 * δ ^ 2) ^ (Real.log ((m : ℝ) / 2) / Real.log 2) * δ * (1 - ξ ^ 2)
  else (1 / 2) * δ ^ 3 * (1 - ξ ^ 2)

/-- A planted full binary tree. Each node stores the affinity on its stem. -/
inductive Branch where
  | leaf (w : ℝ)
  | fork (w : ℝ) (left right : Branch)

namespace Branch

def Leaves : Branch → Type
  | .leaf _ => Unit
  | .fork _ l r => Leaves l ⊕ Leaves r

instance leavesFintype (t : Branch) : Fintype t.Leaves := by
  induction t with
  | leaf w => exact inferInstanceAs (Fintype Unit)
  | fork w l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (Fintype (l.Leaves ⊕ r.Leaves))

instance leavesDecidableEq (t : Branch) : DecidableEq t.Leaves := by
  induction t with
  | leaf w => exact inferInstanceAs (DecidableEq Unit)
  | fork w l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (DecidableEq (l.Leaves ⊕ r.Leaves))

instance leavesNonempty (t : Branch) : Nonempty t.Leaves := by
  induction t with
  | leaf w => exact inferInstanceAs (Nonempty Unit)
  | fork w l r il ir =>
      letI := il
      exact ⟨Sum.inl (Classical.arbitrary l.Leaves)⟩

def Valid (δ η : ℝ) : Branch → Prop
  | .leaf w => δ ≤ w ∧ w ≤ η
  | .fork w l r => δ ≤ w ∧ w ≤ η ∧ Valid δ η l ∧ Valid δ η r

def Interior : Branch → Prop
  | .leaf w => 0 < w ∧ w < 1
  | .fork w l r => 0 < w ∧ w < 1 ∧ Interior l ∧ Interior r

def scalePendants (c : ℝ) : Branch → Branch
  | .leaf w => .leaf (c * w)
  | .fork w l r => .fork w (scalePendants c l) (scalePendants c r)

def scaleLeavesEquiv (c : ℝ) : (t : Branch) → t.Leaves ≃ (t.scalePendants c).Leaves
  | .leaf _ => Equiv.refl Unit
  | .fork _ l r => Equiv.sumCongr (scaleLeavesEquiv c l) (scaleLeavesEquiv c r)

/-- Affinity from the parent of the stem to a leaf. -/
def down : (t : Branch) → t.Leaves → ℝ
  | .leaf w, _ => w
  | .fork w l _, .inl i => w * down l i
  | .fork w _ r, .inr i => w * down r i

/-- Leaf-to-leaf affinities, with the diagonal set to zero. -/
def kernel : (t : Branch) → Matrix t.Leaves t.Leaves ℝ
  | .leaf _, _, _ => 0
  | .fork _ l _, .inl i, .inl j => kernel l i j
  | .fork _ _ r, .inr i, .inr j => kernel r i j
  | .fork _ l r, .inl i, .inr j => down l i * down r j
  | .fork _ l r, .inr i, .inl j => down r i * down l j

def mass (t : Branch) : ℝ := ∑ i, down t i

/-- Sum of all other-leaf affinities when the parent-side mass is `s`. -/
def externalRow (t : Branch) (s : ℝ) (i : t.Leaves) : ℝ :=
  (∑ j, kernel t i j) + down t i * s

end Branch

/-- An unrooted binary tree oriented away from one internal vertex. -/
structure Tripod where
  first : Branch
  second : Branch
  third : Branch

namespace Tripod

def Leaves (T : Tripod) := T.first.Leaves ⊕ (T.second.Leaves ⊕ T.third.Leaves)
instance (T : Tripod) : Fintype T.Leaves := inferInstanceAs
  (Fintype (T.first.Leaves ⊕ (T.second.Leaves ⊕ T.third.Leaves)))
instance (T : Tripod) : DecidableEq T.Leaves := inferInstanceAs
  (DecidableEq (T.first.Leaves ⊕ (T.second.Leaves ⊕ T.third.Leaves)))
instance (T : Tripod) : Nonempty T.Leaves :=
  ⟨Sum.inl (Classical.arbitrary T.first.Leaves)⟩

def Valid (T : Tripod) (δ η : ℝ) : Prop :=
  T.first.Valid δ η ∧ T.second.Valid δ η ∧ T.third.Valid δ η

def Interior (T : Tripod) : Prop :=
  T.first.Interior ∧ T.second.Interior ∧ T.third.Interior

def scalePendants (T : Tripod) (c : ℝ) : Tripod :=
  ⟨T.first.scalePendants c, T.second.scalePendants c, T.third.scalePendants c⟩

def scaleLeavesEquiv (T : Tripod) (c : ℝ) : T.Leaves ≃ (T.scalePendants c).Leaves :=
  Equiv.sumCongr (T.first.scaleLeavesEquiv c)
    (Equiv.sumCongr (T.second.scaleLeavesEquiv c) (T.third.scaleLeavesEquiv c))

/-- The two unit stems are only an encoding of a single three-way root;
they introduce no evolutionary edges or affinity factors. -/
def kernel (T : Tripod) : Matrix T.Leaves T.Leaves ℝ :=
  (Branch.fork 1 T.first (Branch.fork 1 T.second T.third)).kernel

end Tripod

end GuaranteeComparison
