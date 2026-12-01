import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace OpenBookHulls

abbrev Point (d : ℕ) := (Fin d → ℝ) × ℝ

noncomputable def crossing {d : ℕ} (p q : Point d) : Point d :=
  ((q.2 / (p.2 + q.2)) • p.1 + (p.2 / (p.2 + q.2)) • q.1, 0)

structure Sample (d k m : ℕ) where
  point : Fin m → Point d
  page : Fin m → Fin k
  height_nonneg : ∀ a, 0 ≤ (point a).2

noncomputable def original {d k m : ℕ} (D : Sample d k m) (i : Fin k) :
    Finset (Point d) := by
  classical
  exact (Finset.univ.filter fun a => D.page a = i ∨ (D.point a).2 = 0).image D.point

noncomputable def spineInputs {d k m : ℕ} (D : Sample d k m) : Finset (Point d) := by
  classical
  exact (Finset.univ.filter fun a => (D.point a).2 = 0).image D.point

noncomputable def crossPairs {d k m : ℕ} (D : Sample d k m) :
    Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter fun ab => D.page ab.1 ≠ D.page ab.2 ∧
    0 < (D.point ab.1).2 ∧ 0 < (D.point ab.2).2

noncomputable def crossings {d k m : ℕ} (D : Sample d k m) : Finset (Point d) := by
  classical
  exact (crossPairs D).image fun ab => crossing (D.point ab.1) (D.point ab.2)

noncomputable def spineSeeds {d k m : ℕ} (D : Sample d k m) : Finset (Point d) := by
  classical
  exact spineInputs D ∪ crossings D

noncomputable def generators {d k m : ℕ} (D : Sample d k m) (i : Fin k) :
    Finset (Point d) := by
  classical
  exact original D i ∪ crossings D

noncomputable def cell {d k m : ℕ} (D : Sample d k m) (i : Fin k) : Set (Point d) :=
  convexHull ℝ (generators D i : Set (Point d))

/-- A family of page sets, with zero-height copies identified, is geodesically convex
exactly when its page sets are convex and it contains each cross-page spine crossing. -/
structure BookConvex {d k : ℕ} (C : Fin k → Set (Point d)) : Prop where
  nonneg : ∀ i p, p ∈ C i → 0 ≤ p.2
  page_convex : ∀ i, Convex ℝ (C i)
  spine : ∀ i j p, p ∈ C i → p.2 = 0 → p ∈ C j
  cross : ∀ i j r p q, i ≠ j → p ∈ C i → q ∈ C j →
    0 < p.2 → 0 < q.2 → crossing p q ∈ C r

def ContainsSample {d k m : ℕ} (D : Sample d k m)
    (C : Fin k → Set (Point d)) : Prop :=
  ∀ i, (original D i : Set (Point d)) ⊆ C i

def geodesicHull {d k m : ℕ} (D : Sample d k m) (i : Fin k) : Set (Point d) :=
  {p | ∀ C, BookConvex C → ContainsSample D C → p ∈ C i}

/-- Exactly the iterated union-of-geodesics operation, in page coordinates.
`relabel` identifies copies of a spine point without consuming an iteration. -/
inductive Reach {d k m : ℕ} (D : Sample d k m) : ℕ → Fin k → Point d → Prop
  | initial {i p} : p ∈ original D i → Reach D 0 i p
  | keep {n i p} : Reach D n i p → Reach D (n + 1) i p
  | relabel {n i j p} : Reach D n i p → p.2 = 0 → Reach D n j p
  | within {n i p q z} : Reach D n i p → Reach D n i q →
      z ∈ segment ℝ p q → Reach D (n + 1) i z
  | across {n i j p q z} : i ≠ j → Reach D n i p → Reach D n j q →
      0 < p.2 → 0 < q.2 → z ∈ segment ℝ p (crossing p q) →
      Reach D (n + 1) i z
  | atSpine {n i j r p q} : i ≠ j → Reach D n i p → Reach D n j q →
      0 < p.2 → 0 < q.2 → Reach D (n + 1) r (crossing p q)

def embed {d k : ℕ} (i : Fin k) (p : Point d) :
    (Fin d → ℝ) × (Fin k → ℝ) :=
  (p.1, fun j => if i = j then p.2 else 0)

def embeddedHull {d k m : ℕ} (D : Sample d k m) :
    Set ((Fin d → ℝ) × (Fin k → ℝ)) :=
  ⋃ i, embed i '' geodesicHull D i

end OpenBookHulls
-- END SHARED DEFINITIONS

namespace OpenBookHullsChallenge
open OpenBookHulls
variable {d k m : ℕ} (D : Sample d k m)

theorem hull_formula (i : Fin k) :
    geodesicHull D i = cell D i := by
  sorry

theorem spine_formula (i : Fin k) :
    {p ∈ geodesicHull D i | p.2 = 0} =
      convexHull ℝ (spineSeeds D : Set (Point d)) := by
  sorry

theorem finite_termination (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ Reach D (1 + m + m * m) i p := by
  sorry

theorem dimension_termination (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ Reach D (d + 3) i p := by
  sorry

theorem generator_card_bound (i : Fin k) :
    (generators D i).card ≤ m + m * m := by
  sorry

theorem hull_membership_lp (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ ∃ w : Point d → ℝ,
      (∀ z ∈ generators D i, 0 ≤ w z) ∧
      (∑ z ∈ generators D i, w z) = 1 ∧
      (∑ z ∈ generators D i, w z • z) = p := by
  sorry

theorem embedded_hull_compact  :
    IsCompact (embeddedHull D) := by
  sorry

theorem embedded_hull_closed  :
    IsClosed (embeddedHull D) := by
  sorry

end OpenBookHullsChallenge
