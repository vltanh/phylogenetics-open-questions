import Mathlib

/-! Source definitions for overlap-aware, position-retaining phylo-k-mer chaining.
No assertion here concerns biological accuracy or the calibration of a likelihood. -/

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
