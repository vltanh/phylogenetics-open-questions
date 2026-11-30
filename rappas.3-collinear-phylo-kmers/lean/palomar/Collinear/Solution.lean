import Collinear.Main
import Collinear.Counterexample

noncomputable section
namespace CollinearChallenge
open Collinear

theorem fresh_after {k : ℕ} {a b : Anchor} (hab : follows k a b)
    {p : ℕ × ℕ} (hp : p ∈ fresh k a b) :
    a.q + k ≤ p.1 ∧ a.r + k ≤ p.2 := by
  exact Collinear.fresh_after hab hp

theorem fresh_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a b : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) (hab : follows k a b) :
    s ∪ footprint k b = s ∪ fresh k a b ∧ Disjoint s (fresh k a b) := by
  exact Collinear.fresh_union h hab

theorem chain_ordered {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : orderedSites s := by
  exact Collinear.chain_ordered h

theorem chain_score_is_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : v = ∑ p ∈ s, w p.1 p.2 := by
  exact Collinear.chain_score_is_union h

theorem chain_le_dp {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) :
    ∀ n, a.q ≤ n → v ≤ dp k w anchors n a := by
  exact Collinear.chain_le_dp h

theorem dp_attained (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (n : ℕ) (a : Anchor) (ha : a ∈ anchors) :
    ∃ s, Chain k w anchors a s (dp k w anchors n a) := by
  exact Collinear.dp_attained k w anchors n a ha

theorem optimum_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ)
    (hn : ∀ a ∈ anchors, a.q ≤ n) :
    IsGreatest {v | feasibleValue k w anchors v} (optimum k w anchors n) := by
  exact Collinear.optimum_exact k w anchors n hn

theorem certified_table_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) (hu : upperTable k w anchors d)
    (ha : attainedTable k w anchors d) :
    IsGreatest {v | feasibleValue k w anchors v} (maxList 0 (anchors.map d)) := by
  exact Collinear.certified_table_exact k w anchors d hu ha

theorem emit_pos (c a : DNA) : 0 < emit c a := by
  exact Collinear.emit_pos c a

theorem emit_sum (c : DNA) : (∑ a : DNA, emit c a) = 1 := by
  exact Collinear.emit_sum c

theorem window_in_bounds (k j : ℕ) (hj : j ≤ k) (t : Fin k) :
    j + t.val < 2 * k := by
  exact Collinear.window_in_bounds k j hj t

theorem shifted_window (k j : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k (j + 1) word =
      windowScore (centerT k) k j word := by
  exact Collinear.shifted_window k j word

theorem boundary_window (k : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k 0 word =
      windowScore (centerT k) k k word := by
  exact Collinear.boundary_window k word

theorem same_database (k : ℕ) (word : Fin k → DNA) :
    dbScore (centerS k) k word = dbScore (centerT k) k word := by
  exact Collinear.same_database k word

theorem same_database_vector (k : ℕ) :
    dbVector (centerS k) k = dbVector (centerT k) k := by
  exact Collinear.same_database_vector k

theorem full_collinear_self (center : ℕ → DNA) (n : ℕ) :
    FullCollinear center center n := by
  exact Collinear.full_collinear_self center n

theorem no_full_collinear_shift (k : ℕ) (hk : 0 < k) :
    ¬ FullCollinear (centerS k) (centerT k) (2 * k) := by
  exact Collinear.no_full_collinear_shift k hk

theorem no_database_decoder (k : ℕ) (hk : 0 < k) :
    ¬ ∃ decoder : ((Fin k → DNA) → ℝ≥0) → Prop,
      ∀ center : ℕ → DNA,
        decoder (dbVector center k) ↔ FullCollinear (centerS k) center (2 * k) := by
  exact Collinear.no_database_decoder k hk

end CollinearChallenge
