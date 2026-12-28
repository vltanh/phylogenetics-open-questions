import Mathlib

/-!
Definitions for the common-mechanism two-state quartet model.  `site` is twice
the probability of the specified labelled pattern: the factor 1/2 for the
uniform ancestral state is omitted uniformly and cancels between topologies.
-/
noncomputable section

namespace Padding

inductive Topology where
  | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive Character where
  | zero | f | g | s1 | s2
  deriving DecidableEq, Fintype

abbrev Params := Fin 5 → ℝ
abbrev Mask := Fin 32

def bit (c : Mask) (i : Fin 5) : Bool := c.val.testBit i.val

def rightSide : Topology → Fin 4 → Bool
  | .t1 => ![false, false, true, true]
  | .t2 => ![false, true, false, true]
  | .t3 => ![false, true, true, false]

def pattern : Character → Fin 4 → Bool
  | .zero => ![false, false, false, false]
  | .f => ![true, true, false, false]
  | .g => ![true, false, true, false]
  | .s1 => ![true, false, false, false]
  | .s2 => ![false, true, false, false]

def outcome (T : Topology) (c : Mask) (i : Fin 4) : Bool :=
  (bit c i.castSucc).xor (if rightSide T i then bit c 4 else false)

def Accepts (T : Topology) (χ : Character) (c : Mask) : Prop :=
  outcome T c = pattern χ ∨ outcome T c = fun i => !(pattern χ i)

instance (T : Topology) (χ : Character) (c : Mask) : Decidable (Accepts T χ c) :=
  by unfold Accepts; infer_instance

def event : Topology → Character → Finset Mask
  | .t1, .zero => {0, 15, 19, 28}
  | .t1, .f => {3, 12, 16, 31}
  | .t1, .g => {5, 10, 22, 25}
  | .t1, .s1 => {1, 14, 18, 29}
  | .t1, .s2 => {2, 13, 17, 30}
  | .t2, .zero => {0, 15, 21, 26}
  | .t2, .f => {3, 12, 22, 25}
  | .t2, .g => {5, 10, 16, 31}
  | .t2, .s1 => {1, 14, 20, 27}
  | .t2, .s2 => {2, 13, 23, 24}
  | .t3, .zero => {0, 15, 22, 25}
  | .t3, .f => {3, 12, 21, 26}
  | .t3, .g => {5, 10, 19, 28}
  | .t3, .s1 => {1, 14, 23, 24}
  | .t3, .s2 => {2, 13, 20, 27}

def atom (p : Params) (c : Mask) : ℝ :=
  ∏ i : Fin 5, if bit c i then p i else 1 - p i

def expect (p : Params) (w : Mask → ℝ) : ℝ :=
  ∑ c : Mask, w c * atom p c

def site (T : Topology) (χ : Character) (p : Params) : ℝ :=
  expect p (fun c => if c ∈ event T χ then 1 else 0)

def valid (p : Params) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2

def total (p : Params) : ℝ := ∑ i : Fin 5, p i

def mutations (c : Mask) : ℕ := ∑ i : Fin 5, if bit c i then 1 else 0

def score (T : Topology) (χ : Character) : ℕ :=
  ((event T χ).image mutations).min' (by cases T <;> cases χ <;> decide)

def parsimony (T : Topology) (m N : ℕ) : ℕ :=
  (m + 1) * score T .f + m * score T .g + m * score T .s1 +
    m * score T .s2 + N * score T .zero

def likelihood (T : Topology) (m N : ℕ) (p : Params) : ℝ :=
  site T .f p ^ (m + 1) * site T .g p ^ m * site T .s1 p ^ m *
    site T .s2 p ^ m * site T .zero p ^ N

def witnessParams (m N : ℕ) : Params :=
  ![2 * (m : ℝ) / N, 2 * (m : ℝ) / N, 0, 0, (m : ℝ) / N]

/-- The unique MP quartet can be a global maximum-likelihood quartet. -/
def RecoversMP (m N : ℕ) : Prop :=
  ∃ p : Params, valid p ∧ ∀ (T : Topology) (r : Params), valid r →
    likelihood T m N r ≤ likelihood .t1 m N p

/-- An eventual sufficient bound, restricted to this explicit alignment family.
Any bound valid for all binary alignments is necessarily a `FamilyThreshold`. -/
def FamilyThreshold (B : ℕ → ℕ) : Prop :=
  ∀ m N : ℕ, B (4*m+1) ≤ N → RecoversMP m N

noncomputable def largeUpper (_m N : ℕ) : ℝ := (4999 / 5000 : ℝ) ^ N

noncomputable def smallUpper (m N : ℕ) : ℝ :=
  (4 / 3125 : ℝ) ^ m * (201 / 200 : ℝ) ^ (5 * m + 1) *
    (((5 * m + 1 : ℕ) : ℝ) / ((999 / 1000 : ℝ) * (N : ℝ))) ^ (5 * m + 1) *
    Real.exp (-((5 * m + 1 : ℕ) : ℝ))

noncomputable def lowerWitness (m N : ℕ) : ℝ :=
  4 * (16 : ℝ) ^ m * ((m : ℝ) / (N : ℝ)) ^ (5 * m + 2) *
    (1 - 2 * (m : ℝ) / (N : ℝ)) ^ (2 * N + 4 * m) *
    (1 - (m : ℝ) / (N : ℝ)) ^ (N + 3 * m + 1)

end Padding
