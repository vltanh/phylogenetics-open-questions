import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace Collinear
noncomputable section

structure Anchor where
  q : ℕ
  r : ℕ
  deriving DecidableEq, Repr

def follows (k : ℕ) (a b : Anchor) : Prop :=
  a.q < b.q ∧ a.r < b.r ∧
    ((a.q + k ≤ b.q ∧ a.r + k ≤ b.r) ∨ b.q + a.r = a.q + b.r)

instance (k : ℕ) (a b : Anchor) : Decidable (follows k a b) :=
  by unfold follows; infer_instance

def site (a : Anchor) (t : ℕ) : ℕ × ℕ := (a.q + t, a.r + t)

def footprint (k : ℕ) (a : Anchor) : Finset (ℕ × ℕ) :=
  (Finset.range k).image (site a)

def orderedSites (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ s, ∀ t ∈ s, p.1 < t.1 ↔ p.2 < t.2

def fresh (k : ℕ) (a b : Anchor) : Finset (ℕ × ℕ) :=
  (Finset.Ico (a.q + k - b.q) k).image (site b)

def full (k : ℕ) (w : ℕ → ℕ → ℝ) (a : Anchor) : ℝ :=
  ∑ t ∈ Finset.range k, w (a.q + t) (a.r + t)

def increment (k : ℕ) (w : ℕ → ℕ → ℝ) (a b : Anchor) : ℝ :=
  ∑ t ∈ Finset.Ico (a.q + k - b.q) k, w (b.q + t) (b.r + t)

/- A chain records its actual union of mapped (query, reference) sites.
   Each step charges only the fresh suffix of the new anchor. -/
inductive Chain (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) :
    Anchor → Finset (ℕ × ℕ) → ℝ → Prop
  | single {a : Anchor} (ha : a ∈ anchors) :
      Chain k w anchors a (footprint k a) (full k w a)
  | step {a b : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
      (previous : Chain k w anchors a s v) (hb : b ∈ anchors)
      (hab : follows k a b) :
      Chain k w anchors b (s ∪ footprint k b) (v + increment k w a b)

def feasibleValue (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (v : ℝ) : Prop :=
  v = 0 ∨ ∃ a s, Chain k w anchors a s v

def maxList (base : ℝ) : List ℝ → ℝ
  | [] => base
  | x :: xs => max x (maxList base xs)

/- n is a bound on the number of predecessor steps.  The executable uses the
   equivalent acyclic table recurrence, rather than expanding this definition. -/
def dp (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) : ℕ → Anchor → ℝ
  | 0, a => full k w a
  | n + 1, a =>
      maxList (full k w a)
        (((anchors.filter fun b => decide (follows k b a))).map
          fun b => dp k w anchors n b + increment k w b a)

def optimum (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ) : ℝ :=
  maxList 0 (anchors.map fun a => dp k w anchors n a)

def upperTable (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) : Prop :=
  (∀ a ∈ anchors, full k w a ≤ d a) ∧
    ∀ a ∈ anchors, ∀ b ∈ anchors, follows k a b →
      d a + increment k w a b ≤ d b

def attainedTable (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) : Prop :=
  ∀ a ∈ anchors, ∃ s, Chain k w anchors a s (d a)

end
end Collinear
-- END SHARED DEFINITIONS

-- BEGIN COUNTEREXAMPLE DEFINITIONS
namespace Collinear
noncomputable section

abbrev DNA := Fin 4

/-- The preferred base has probability 1/2; each other base has probability 1/6. -/
def emit (c a : DNA) : ℝ≥0 := if c = a then 1 / 2 else 1 / 6

/-- Restricted to positions 0,...,2k-1, this is A^k C A^(k-1). -/
def centerS (k i : ℕ) : DNA := if i = k then 1 else 0

/-- Restricted to positions 0,...,2k-1, this is A^(k-1) C A^k. -/
def centerT (k i : ℕ) : DNA := if i + 1 = k then 1 else 0

def windowScore (center : ℕ → DNA) (k j : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  ∏ t : Fin k, emit (center (j + t.val)) (word t)

/-- There are exactly k+1 length-k windows in a length-2k profile. -/
def dbScore (center : ℕ → DNA) (k : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  (Finset.range (k + 1)).sup fun j => windowScore center k j word

def dbVector (center : ℕ → DNA) (k : ℕ) : (Fin k → DNA) → ℝ≥0 :=
  fun word => dbScore center k word

/-- Full ordered matching of preferred symbols, without reusing either position. -/
def FullCollinear (query reference : ℕ → DNA) (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin n, StrictMono f ∧
    ∀ i : Fin n, query i.val = reference (f i).val

end
end Collinear
-- END COUNTEREXAMPLE DEFINITIONS


noncomputable section
namespace CollinearChallenge
open Collinear

theorem fresh_after {k : ℕ} {a b : Anchor} (hab : follows k a b)
    {p : ℕ × ℕ} (hp : p ∈ fresh k a b) :
    a.q + k ≤ p.1 ∧ a.r + k ≤ p.2 := by
  sorry

theorem fresh_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a b : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) (hab : follows k a b) :
    s ∪ footprint k b = s ∪ fresh k a b ∧ Disjoint s (fresh k a b) := by
  sorry

theorem chain_ordered {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : orderedSites s := by
  sorry

theorem chain_score_is_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : v = ∑ p ∈ s, w p.1 p.2 := by
  sorry

theorem chain_le_dp {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) :
    ∀ n, a.q ≤ n → v ≤ dp k w anchors n a := by
  sorry

theorem dp_attained (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (n : ℕ) (a : Anchor) (ha : a ∈ anchors) :
    ∃ s, Chain k w anchors a s (dp k w anchors n a) := by
  sorry

theorem optimum_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ)
    (hn : ∀ a ∈ anchors, a.q ≤ n) :
    IsGreatest {v | feasibleValue k w anchors v} (optimum k w anchors n) := by
  sorry

theorem certified_table_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) (hu : upperTable k w anchors d)
    (ha : attainedTable k w anchors d) :
    IsGreatest {v | feasibleValue k w anchors v} (maxList 0 (anchors.map d)) := by
  sorry

theorem emit_pos (c a : DNA) : 0 < emit c a := by
  sorry

theorem emit_sum (c : DNA) : (∑ a : DNA, emit c a) = 1 := by
  sorry

theorem window_in_bounds (k j : ℕ) (hj : j ≤ k) (t : Fin k) :
    j + t.val < 2 * k := by
  sorry

theorem shifted_window (k j : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k (j + 1) word =
      windowScore (centerT k) k j word := by
  sorry

theorem boundary_window (k : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k 0 word =
      windowScore (centerT k) k k word := by
  sorry

theorem same_database (k : ℕ) (word : Fin k → DNA) :
    dbScore (centerS k) k word = dbScore (centerT k) k word := by
  sorry

theorem same_database_vector (k : ℕ) :
    dbVector (centerS k) k = dbVector (centerT k) k := by
  sorry

theorem full_collinear_self (center : ℕ → DNA) (n : ℕ) :
    FullCollinear center center n := by
  sorry

theorem no_full_collinear_shift (k : ℕ) (hk : 0 < k) :
    ¬ FullCollinear (centerS k) (centerT k) (2 * k) := by
  sorry

theorem no_database_decoder (k : ℕ) (hk : 0 < k) :
    ¬ ∃ decoder : ((Fin k → DNA) → ℝ≥0) → Prop,
      ∀ center : ℕ → DNA,
        decoder (dbVector center k) ↔ FullCollinear (centerS k) center (2 * k) := by
  sorry

end CollinearChallenge
