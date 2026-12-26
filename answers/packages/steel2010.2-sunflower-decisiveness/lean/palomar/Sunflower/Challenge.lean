import Mathlib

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

namespace SunflowerChallenge
open Sunflower
open scoped BigOperators

theorem block_card (e m b : ℕ) :
    Fintype.card (BlockHistory e m b) = blockWays e m b := by
  sorry

theorem a_above (m b : ℕ) (h : m < b) : a m b = 0 := by
  sorry

theorem block_closed (e m b : ℕ) :
    blockWays e m b = e.descFactorial b * a m b := by
  sorry

theorem good_card (e : ℕ) (ms : List ℕ) :
    Fintype.card (GoodHistory e ms) = goodWays e ms := by
  sorry

theorem falling_join (e b c : ℕ) :
    e.descFactorial b * (e - b).descFactorial c = e.descFactorial (b + c) := by
  sorry

theorem count_formula (e : ℕ) (ms : List ℕ) : goodWays e ms = closedCount e ms := by
  sorry

theorem used_le (ms : List ℕ) (bs : Occupancies ms) : used ms bs ≤ ms.sum := by
  sorry

theorem excessive_occupancy_zero (e : ℕ) (ms : List ℕ) (bs : Occupancies ms)
    (h : e < used ms bs) :
    e.descFactorial (used ms bs) * occupancyWeight ms bs = 0 := by
  sorry

theorem full_card (e n : ℕ) : Fintype.card (FullHistory e n) = totalWays e n := by
  sorry

theorem total_positive (e n : ℕ) (he : 0 < e) : 0 < totalWays e n := by
  sorry

theorem probability_formula (e : ℕ) (ms : List ℕ) :
    successProbability e ms = (closedCount e ms : ℚ) / (totalWays e ms.sum : ℚ) := by
  sorry

theorem coefficient_convolution (m : ℕ) (ms : List ℕ) (b : ℕ) :
    coefficient (m :: ms) b =
      ∑ j : Fin (m + 1), if j.val ≤ b then a m j.val * coefficient ms (b - j.val) else 0 := by
  sorry

theorem count_by_coefficients (e : ℕ) (ms : List ℕ) :
    closedCount e ms =
      ∑ b : Fin (ms.sum + 1), e.descFactorial b.val * coefficient ms b.val := by
  sorry

theorem zero_color (e : ℕ) (ms : List ℕ) : goodWays e (0 :: ms) = goodWays e ms := by
  sorry

theorem remove_zero_colors (e : ℕ) (ms : List ℕ) :
    goodWays e ms = goodWays e (removeZeros ms) := by
  sorry

theorem one_color_step (e : ℕ) (ms : List ℕ) :
    goodWays e (1 :: ms) = e * goodWays (e - 1) ms := by
  sorry

theorem singleton_petals (e r : ℕ) : goodWays e (List.replicate r 1) = e.descFactorial r := by
  sorry

theorem positive_weight_uses_slots (ms : List ℕ) (bs : Occupancies ms)
    (hp : ∀ m ∈ ms, 0 < m) (hw : 0 < occupancyWeight ms bs) :
    ms.length ≤ used ms bs := by
  sorry

theorem too_many_colors (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) (h : e < ms.length) : goodWays e ms = 0 := by
  sorry

theorem a_one_positive (m : ℕ) (hm : 0 < m) : 0 < a m 1 := by
  sorry

theorem good_positive (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) (h : ms.length ≤ e) : 0 < goodWays e ms := by
  sorry

theorem capacity_iff (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) : 0 < goodWays e ms ↔ ms.length ≤ e := by
  sorry

theorem merge_singles {Color Edge Obj Data : Type*}
    [DecidableEq Color] [DecidableEq Edge]
    (support : Color → Finset Edge) (obs : Obj → Finset Color → Data)
    (t t' : Obj) (colors : Finset Color)
    (hempty : obs t ∅ = obs t' ∅)
    (hpair : colors.Pairwise fun i j => Disjoint (support i) (support j))
    (hmerge : ∀ A B : Finset Color,
      Disjoint (UnionSupport support A) (UnionSupport support B) →
      obs t A = obs t' A → obs t B = obs t' B →
      obs t (A ∪ B) = obs t' (A ∪ B))
    (hsingle : SameSingles obs colors t t') : obs t colors = obs t' colors := by
  sorry

theorem overlap_prevents_uniqueness {Color Edge Obj Data : Type*}
    [DecidableEq Color] [DecidableEq Edge]
    (support : Color → Finset Edge) (obs : Obj → Finset Color → Data)
    (t : Obj) (colors : Finset Color)
    (restrict : ∀ t' A i, i ∈ A → obs t A = obs t' A → obs t {i} = obs t' {i})
    (ambiguous : ∀ i ∈ colors,
      ¬Disjoint (support i) (UnionSupport support (colors.erase i)) →
      ∃ t', t' ≠ t ∧ obs t {i} = obs t' {i} ∧
        obs t (colors.erase i) = obs t' (colors.erase i))
    (unique : ∀ t', SameSingles obs colors t t' → t' = t) :
    colors.Pairwise fun i j => Disjoint (support i) (support j) := by
  sorry

theorem observation_monotonicity {Obj Data : Type*} {I J : Type*}
    (small : Obj → I → Data) (large : Obj → J → Data) (t : Obj)
    (determines : ∀ t', (∀ j, large t j = large t' j) → ∀ i, small t i = small t' i)
    (unique : ∀ t', (∀ i, small t i = small t' i) → t' = t) :
    ∀ t', (∀ j, large t j = large t' j) → t' = t := by
  sorry

end SunflowerChallenge
