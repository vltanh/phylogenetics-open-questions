import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace PTPExtrema

/-- A rooted binary tree; each fork stores its two outgoing branch lengths. -/
inductive Tree where
  | leaf : Tree
  | fork (a b : ℝ) (left right : Tree) : Tree

/-- An actual rooted, full-binary speciation subtree, specified by stop/split decisions. -/
inductive Cut : Tree → Type where
  | stop (t : Tree) : Cut t
  | split {a b : ℝ} {l r : Tree} (left : Cut l) (right : Cut r) :
      Cut (Tree.fork a b l r)

abbrev Summary := ℕ × ℝ

def internal : Tree → ℕ
  | .leaf => 0
  | .fork _ _ l r => internal l + internal r + 1

def totalLength : Tree → ℝ
  | .leaf => 0
  | .fork a b l r => totalLength l + totalLength r + a + b

/-- The first coordinate counts expanded internal nodes, hence half the speciation edges. -/
def merge (a b : ℝ) (x y : Summary) : Summary :=
  (x.1 + y.1 + 1, x.2 + y.2 + a + b)

def stats : {t : Tree} → Cut t → Summary
  | _, .stop _ => (0, 0)
  | _, @Cut.split a b _ _ x y => merge a b (stats x) (stats y)

def speciesCount : {t : Tree} → Cut t → ℕ
  | _, .stop _ => 1
  | _, .split x y => speciesCount x + speciesCount y

noncomputable def join (a b : ℝ) (A B : Finset Summary) : Finset Summary := by
  classical
  exact insert (0, 0) ((A ×ˢ B).image (fun p => merge a b p.1 p.2))

noncomputable def allStats : Tree → Finset Summary
  | .leaf => {(0, 0)}
  | .fork a b l r => join a b (allStats l) (allStats r)

/-- Keep both length extrema at every expanded-node count. -/
noncomputable def trim (A : Finset Summary) : Finset Summary := by
  classical
  exact A.filter (fun x =>
    (∀ y ∈ A, y.1 = x.1 → x.2 ≤ y.2) ∨
    (∀ y ∈ A, y.1 = x.1 → y.2 ≤ x.2))

noncomputable def table : Tree → Finset Summary
  | .leaf => {(0, 0)}
  | .fork a b l r => trim (join a b (table l) (table r))

/-- Retained summaries are feasible and bracket every original summary at its count. -/
def Envelope (A B : Finset Summary) : Prop :=
  B ⊆ A ∧ ∀ x ∈ A, ∃ lo ∈ B, ∃ hi ∈ B,
    lo.1 = x.1 ∧ hi.1 = x.1 ∧ lo.2 ≤ x.2 ∧ x.2 ≤ hi.2

/-- Actual two-rate exponential log likelihood, with any count-only penalty. -/
noncomputable def logScore (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ) (x : Summary) : ℝ :=
  (2 * x.1 : ℕ) * Real.log rs - rs * x.2 +
  (2 * internal t - 2 * x.1 : ℕ) * Real.log rc - rc * (totalLength t - x.2) -
  penalty x.1

/-- An arbitrary fixed admissible rate set, including positivity or rate order if desired. -/
def UpperBound (t : Tree) (A : Finset Summary) (admissible : ℝ → ℝ → Prop)
    (penalty : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ x ∈ A, ∀ rs rc, admissible rs rc → logScore t penalty rs rc x ≤ u

/-- Number of count-pairs in the dense min/max recurrence. -/
def pairWork : Tree → ℕ
  | .leaf => 0
  | .fork _ _ l r => pairWork l + pairWork r + (internal l + 1) * (internal r + 1)

end PTPExtrema
-- END SHARED DEFINITIONS

namespace PTPExtremaChallenge
open PTPExtrema

theorem stats_mem {t : Tree} (c : Cut t) : stats c ∈ allStats t := by
  sorry

theorem stats_witness (t : Tree) {x : Summary} (hx : x ∈ allStats t) :
    ∃ c : Cut t, stats c = x := by
  sorry

theorem trim_envelope (A : Finset Summary) : Envelope A (trim A) := by
  sorry

theorem table_envelope (t : Tree) : Envelope (allStats t) (table t) := by
  sorry

theorem trim_fiber_card_le_two (A : Finset Summary) (k : ℕ) :
    ((trim A).filter (fun x => x.1 = k)).card ≤ 2 := by
  sorry

theorem score_difference (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ)
    {x y : Summary} (hk : x.1 = y.1) :
    logScore t penalty rs rc y - logScore t penalty rs rc x =
      (rc - rs) * (y.2 - x.2) := by
  sorry

theorem cut_dominated (t : Tree) (c : Cut t) (penalty : ℕ → ℝ) (rs rc : ℝ) :
    ∃ d : Cut t, stats d ∈ table t ∧ (stats d).1 = (stats c).1 ∧
      logScore t penalty rs rc (stats c) ≤ logScore t penalty rs rc (stats d) := by
  sorry

theorem upper_bounds_iff (t : Tree) (admissible : ℝ → ℝ → Prop)
    (penalty : ℕ → ℝ) (u : ℝ) :
    UpperBound t (allStats t) admissible penalty u ↔
      UpperBound t (table t) admissible penalty u := by
  sorry

theorem ordered_endpoint (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ)
    {x y : Summary} (hk : x.1 = y.1) (hxy : x.2 ≤ y.2) (hr : rs ≤ rc) :
    logScore t penalty rs rc x ≤ logScore t penalty rs rc y := by
  sorry

theorem pair_work_exact (t : Tree) :
    2 * pairWork t = internal t * (internal t + 1) := by
  sorry

theorem trim_eq_of_envelope {A B : Finset Summary} (h : Envelope A B) :
    trim A = trim B := by
  sorry

theorem trim_insert (A : Finset Summary) (z : Summary) :
    trim (insert z A) = trim (insert z (trim A)) := by
  sorry

theorem species_count_eq {t : Tree} (c : Cut t) :
    speciesCount c = (stats c).1 + 1 := by
  sorry

theorem stats_count_le {t : Tree} (c : Cut t) : (stats c).1 ≤ internal t := by
  sorry

theorem table_count_le (t : Tree) {x : Summary} (hx : x ∈ table t) :
    x.1 ≤ internal t := by
  sorry

theorem table_fiber_card_le_two (t : Tree) (k : ℕ) :
    ((table t).filter (fun x => x.1 = k)).card ≤ 2 := by
  sorry

theorem table_card_le (t : Tree) : (table t).card ≤ 2 * (internal t + 1) := by
  sorry

theorem exponential_mle (n s rate : ℝ) (hn : 0 < n) (hs : 0 < s)
    (hr : 0 < rate) :
    n * Real.log rate - rate * s ≤ n * Real.log (n / s) - n := by
  sorry

theorem exponential_mle_attained (n s : ℝ) (hs : 0 < s) :
    n * Real.log (n / s) - (n / s) * s = n * Real.log (n / s) - n := by
  sorry

theorem ordered_pooled_bound (a b A B rs rc : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hrs : 0 < rs) (hrc : 0 < rc) (horder : rs ≤ rc)
    (hmeans : b * A ≤ a * B) :
    a * Real.log rs - rs * A + (b * Real.log rc - rc * B) ≤
      (a + b) * Real.log ((a + b) / (A + B)) - (a + b) := by
  sorry

theorem ordered_pooled_attained (a b A B : ℝ) (h : 0 < A + B) :
    a * Real.log ((a + b) / (A + B)) - ((a + b) / (A + B)) * A +
      (b * Real.log ((a + b) / (A + B)) - ((a + b) / (A + B)) * B) =
      (a + b) * Real.log ((a + b) / (A + B)) - (a + b) := by
  sorry

end PTPExtremaChallenge
