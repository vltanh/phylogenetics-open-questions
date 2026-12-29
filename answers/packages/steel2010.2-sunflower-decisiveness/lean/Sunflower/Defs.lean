import Mathlib

/-! Definitions for an explicit edge-insertion model. No theorem of tree
representation or random-tree generation is postulated as a Lean axiom. The
connection to phylogenetic trees is the cited, classical insertion bijection. -/

-- BEGIN SHARED DEFINITIONS
namespace Finset
/-- Compatibility name for the finite-set pairwise predicate. -/
abbrev Pairwise {α : Type*} (s : Finset α) (r : α → α → Prop) : Prop := (s : Set α).Pairwise r
end Finset
namespace Sunflower
open scoped BigOperators

/-- Canonical histories of one color, with exactly `b` base slots used. A
reuse records one of the `2*m+b` existing edges; a birth records one of the
`e-b` still empty base slots. Choices are ordered deterministically. -/
def BlockHistory (e : ℕ) : ℕ → ℕ → Type
  | 0, b => if b = 0 then Unit else Empty
  | _ + 1, 0 => Empty
  | m + 1, b + 1 =>
      (BlockHistory e m (b + 1) × Fin (2 * m + b + 1)) ⊕
      (BlockHistory e m b × Fin (e - b))

instance blockHistoryFintype (e m b : ℕ) : Fintype (BlockHistory e m b) := by
  induction m generalizing b with
  | zero =>
      dsimp [BlockHistory]
      split_ifs <;> infer_instance
  | succ m ih =>
      cases b with
      | zero => exact inferInstanceAs (Fintype Empty)
      | succ b =>
          letI := ih b
          letI := ih (b + 1)
          exact inferInstanceAs (Fintype
            ((BlockHistory e m (b + 1) × Fin (2 * m + b + 1)) ⊕
             (BlockHistory e m b × Fin (e - b))))

def blockWays (e : ℕ) : ℕ → ℕ → ℕ
  | 0, b => if b = 0 then 1 else 0
  | _ + 1, 0 => 0
  | m + 1, b + 1 =>
      (2 * m + b + 1) * blockWays e m (b + 1) +
      (e - b) * blockWays e m b

/-- The bin-name-independent occupancy coefficients. -/
def a : ℕ → ℕ → ℕ
  | 0, b => if b = 0 then 1 else 0
  | _ + 1, 0 => 0
  | m + 1, b + 1 => (2 * m + b + 1) * a m (b + 1) + a m b

/-- All good histories, processed color by color. On entering the next
color, discard occupied slots and put the remaining slots in their inherited
order. This does not identify any choices made by an earlier color. -/
def GoodHistory (e : ℕ) : List ℕ → Type
  | [] => Unit
  | m :: ms => Σ b : Fin (m + 1), BlockHistory e m b.val × GoodHistory (e - b.val) ms

instance goodHistoryFintype (e : ℕ) (ms : List ℕ) : Fintype (GoodHistory e ms) := by
  induction ms generalizing e with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons m ms ih =>
      letI : ∀ b : Fin (m + 1), Fintype (GoodHistory (e - b.val) ms) :=
        fun b => ih (e - b.val)
      exact inferInstanceAs (Fintype
        (Σ b : Fin (m + 1), BlockHistory e m b.val × GoodHistory (e - b.val) ms))

def goodWays (e : ℕ) : List ℕ → ℕ
  | [] => 1
  | m :: ms => ∑ b : Fin (m + 1), blockWays e m b.val * goodWays (e - b.val) ms

def removeZeros : List ℕ → List ℕ
  | [] => []
  | m :: ms => if m = 0 then removeZeros ms else m :: removeZeros ms

/-- Occupancy vectors, one entry per color, each bounded by its leaf count. -/
def Occupancies : List ℕ → Type
  | [] => Unit
  | m :: ms => Fin (m + 1) × Occupancies ms

instance occupanciesFintype (ms : List ℕ) : Fintype (Occupancies ms) := by
  induction ms with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons m ms ih =>
      letI := ih
      exact inferInstanceAs (Fintype (Fin (m + 1) × Occupancies ms))

def used : (ms : List ℕ) → Occupancies ms → ℕ
  | [], _ => 0
  | _ :: ms, (b, bs) => b.val + used ms bs

def occupancyWeight : (ms : List ℕ) → Occupancies ms → ℕ
  | [], _ => 1
  | m :: ms, (b, bs) => a m b.val * occupancyWeight ms bs

def closedCount (e : ℕ) (ms : List ℕ) : ℕ :=
  ∑ bs : Occupancies ms, e.descFactorial (used ms bs) * occupancyWeight ms bs

/-- Coefficient of the product of the one-color occupancy polynomials. -/
def coefficient (ms : List ℕ) (b : ℕ) : ℕ :=
  ∑ bs : Occupancies ms, if used ms bs = b then occupancyWeight ms bs else 0

/-- Every full insertion history chooses one of E+2s edges at step s. -/
def FullHistory (e n : ℕ) := (s : Fin n) → Fin (e + 2 * s.val)

instance fullHistoryFintype (e n : ℕ) : Fintype (FullHistory e n) :=
  inferInstanceAs (Fintype ((s : Fin n) → Fin (e+2*s.val)))

def totalWays (e n : ℕ) : ℕ := ∏ s : Fin n, (e + 2 * s.val)

def successProbability (e : ℕ) (ms : List ℕ) : ℚ :=
  (goodWays e ms : ℚ) / (totalWays e ms.sum : ℚ)

/-- Equality of the separate observations in a projection system. -/
def SameSingles {Color Obj Data : Type*} (obs : Obj → Finset Color → Data)
    (colors : Finset Color) (t t' : Obj) : Prop :=
  ∀ i ∈ colors, obs t {i} = obs t' {i}

def UnionSupport {Color Edge : Type*} [DecidableEq Edge]
    (support : Color → Finset Edge) (colors : Finset Color) : Finset Edge :=
  colors.biUnion support

end Sunflower
-- END SHARED DEFINITIONS
