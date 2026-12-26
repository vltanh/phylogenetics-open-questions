import PTPExtrema.Main

namespace PTPExtremaChallenge
open PTPExtrema

theorem stats_mem {t : Tree} (c : Cut t) : stats c ∈ allStats t := by
  exact PTPExtrema.stats_mem c

theorem stats_witness (t : Tree) {x : Summary} (hx : x ∈ allStats t) :
    ∃ c : Cut t, stats c = x := by
  exact PTPExtrema.stats_witness t hx

theorem trim_envelope (A : Finset Summary) : Envelope A (trim A) := by
  exact PTPExtrema.trim_envelope A

theorem table_envelope (t : Tree) : Envelope (allStats t) (table t) := by
  exact PTPExtrema.table_envelope t

theorem trim_fiber_card_le_two (A : Finset Summary) (k : ℕ) :
    ((trim A).filter (fun x => x.1 = k)).card ≤ 2 := by
  exact PTPExtrema.trim_fiber_card_le_two A k

theorem score_difference (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ)
    {x y : Summary} (hk : x.1 = y.1) :
    logScore t penalty rs rc y - logScore t penalty rs rc x =
      (rc - rs) * (y.2 - x.2) := by
  exact PTPExtrema.score_difference t penalty rs rc hk

theorem cut_dominated (t : Tree) (c : Cut t) (penalty : ℕ → ℝ) (rs rc : ℝ) :
    ∃ d : Cut t, stats d ∈ table t ∧ (stats d).1 = (stats c).1 ∧
      logScore t penalty rs rc (stats c) ≤ logScore t penalty rs rc (stats d) := by
  exact PTPExtrema.cut_dominated t c penalty rs rc

theorem upper_bounds_iff (t : Tree) (admissible : ℝ → ℝ → Prop)
    (penalty : ℕ → ℝ) (u : ℝ) :
    UpperBound t (allStats t) admissible penalty u ↔
      UpperBound t (table t) admissible penalty u := by
  exact PTPExtrema.upper_bounds_iff t admissible penalty u

theorem ordered_endpoint (t : Tree) (penalty : ℕ → ℝ) (rs rc : ℝ)
    {x y : Summary} (hk : x.1 = y.1) (hxy : x.2 ≤ y.2) (hr : rs ≤ rc) :
    logScore t penalty rs rc x ≤ logScore t penalty rs rc y := by
  exact PTPExtrema.ordered_endpoint t penalty rs rc hk hxy hr

theorem pair_work_exact (t : Tree) :
    2 * pairWork t = internal t * (internal t + 1) := by
  exact PTPExtrema.pair_work_exact t

theorem trim_eq_of_envelope {A B : Finset Summary} (h : Envelope A B) :
    trim A = trim B := by
  exact PTPExtrema.trim_eq_of_envelope h

theorem trim_insert (A : Finset Summary) (z : Summary) :
    trim (insert z A) = trim (insert z (trim A)) := by
  exact PTPExtrema.trim_insert A z

theorem species_count_eq {t : Tree} (c : Cut t) :
    speciesCount c = (stats c).1 + 1 := by
  exact PTPExtrema.species_count_eq c

theorem stats_count_le {t : Tree} (c : Cut t) : (stats c).1 ≤ internal t := by
  exact PTPExtrema.stats_count_le c

theorem table_count_le (t : Tree) {x : Summary} (hx : x ∈ table t) :
    x.1 ≤ internal t := by
  exact PTPExtrema.table_count_le t hx

theorem table_fiber_card_le_two (t : Tree) (k : ℕ) :
    ((table t).filter (fun x => x.1 = k)).card ≤ 2 := by
  exact PTPExtrema.table_fiber_card_le_two t k

theorem table_card_le (t : Tree) : (table t).card ≤ 2 * (internal t + 1) := by
  exact PTPExtrema.table_card_le t

theorem exponential_mle (n s rate : ℝ) (hn : 0 < n) (hs : 0 < s)
    (hr : 0 < rate) :
    n * Real.log rate - rate * s ≤ n * Real.log (n / s) - n := by
  exact PTPExtrema.exponential_mle n s rate hn hs hr

theorem exponential_mle_attained (n s : ℝ) (hs : 0 < s) :
    n * Real.log (n / s) - (n / s) * s = n * Real.log (n / s) - n := by
  exact PTPExtrema.exponential_mle_attained n s hs

theorem ordered_pooled_bound (a b A B rs rc : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hrs : 0 < rs) (hrc : 0 < rc) (horder : rs ≤ rc)
    (hmeans : b * A ≤ a * B) :
    a * Real.log rs - rs * A + (b * Real.log rc - rc * B) ≤
      (a + b) * Real.log ((a + b) / (A + B)) - (a + b) := by
  exact PTPExtrema.ordered_pooled_bound a b A B rs rc ha hb hA hB hrs hrc horder hmeans

theorem ordered_pooled_attained (a b A B : ℝ) (h : 0 < A + B) :
    a * Real.log ((a + b) / (A + B)) - ((a + b) / (A + B)) * A +
      (b * Real.log ((a + b) / (A + B)) - ((a + b) / (A + B)) * B) =
      (a + b) * Real.log ((a + b) / (A + B)) - (a + b) := by
  exact PTPExtrema.ordered_pooled_attained a b A B h

end PTPExtremaChallenge
