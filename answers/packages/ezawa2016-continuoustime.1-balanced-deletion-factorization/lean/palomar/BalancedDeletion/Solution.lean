module

public import BalancedDeletion.Main

@[expose] public section

namespace BalancedDeletionChallenge

open BalancedDeletion

variable {n : ℕ}

theorem balanced_iff_two_probes (w : Rates n) :
    Balanced w ↔ ∀ S,
      forward w (profile n 1) S = forward (unitRates n) (profile n 1) S ∧
      forward w (profile n 2) S = forward (unitRates n) (profile n 2) S := by
  exact BalancedDeletion.balanced_iff_two_probes w

theorem forward_unique (w : Rates n) (p q : ℝ → State n → ℝ)
    (hp : IsForwardSolution w p) (hq : IsForwardSolution w q) : p = q := by
  exact BalancedDeletion.forward_unique w p q hp hq

theorem iid_forward_iff_balanced (w : Rates n) :
    IsForwardSolution w (iidLaw n) ↔ Balanced w := by
  exact BalancedDeletion.iid_forward_iff_balanced w

theorem endpoint_law_iff_balanced (w : Rates n) (p : ℝ → State n → ℝ)
    (hp : IsForwardSolution w p) : p = iidLaw n ↔ Balanced w := by
  exact BalancedDeletion.endpoint_law_iff_balanced w p hp

theorem iid_nonnegative (t : ℝ) (ht : 0 ≤ t) (S : State n) :
    0 ≤ iidLaw n t S := by
  exact BalancedDeletion.iid_nonnegative t ht S

theorem iid_normalized (t : ℝ) : (∑ S : State n, iidLaw n t S) = 1 := by
  exact BalancedDeletion.iid_normalized t

theorem one_deletion_ratio (t : ℝ) (i : Fin n) :
    iidLaw n t (Finset.univ.erase i) / noEvent n t = localFactor t := by
  exact BalancedDeletion.one_deletion_ratio t i

theorem factorization_from_isolated_histories (t : ℝ) (S : State n) :
    iidLaw n t S = noEvent n t *
      ∏ i ∈ Sᶜ, (iidLaw n t (Finset.univ.erase i) / noEvent n t) := by
  exact BalancedDeletion.factorization_from_isolated_histories t S

theorem exit_increment (w : Rates n) (h : Balanced w) (S : State n)
    (i : Fin n) (hi : i ∈ S) : outgoing w (S.erase i) - outgoing w S = -1 := by
  exact BalancedDeletion.exit_increment w h S i hi

theorem history_mass_formula (w : Rates n)
    (hin : ∀ S, incoming w S = ((n - S.card : ℕ) : ℝ)) :
    ∀ r S, historyMass w r S =
      if r = n - S.card then (Nat.factorial r : ℝ) else 0 := by
  exact BalancedDeletion.history_mass_formula w hin

theorem cycle_balanced (e : ℝ) : Balanced (cycleRates e) := by
  exact BalancedDeletion.cycle_balanced e

theorem cycle_strictly_positive (e : ℝ) (hl : -1 < e) (hu : e < 1) :
    ∀ S i, i ∈ S → 0 < cycleRates e S i := by
  exact BalancedDeletion.cycle_strictly_positive e hl hu

theorem cycle_not_local (e : ℝ) (he : e ≠ 0) : ¬ Local (cycleRates e) := by
  exact BalancedDeletion.cycle_not_local e he

theorem cycle_two_deletion_weights (e : ℝ) :
    cycleRates e Finset.univ 0 * cycleRates e {1, 2} 1 +
    cycleRates e Finset.univ 1 * cycleRates e {0, 2} 0 = 2 := by
  exact BalancedDeletion.cycle_two_deletion_weights e

theorem three_site_classification (w : Rates 3) (hb : Balanced w) :
    ∀ S i, i ∈ S → w S i = cycleRates (w {0, 1} 0 - 1) S i := by
  exact BalancedDeletion.three_site_classification w hb

theorem three_site_nonnegative_classification (w : Rates 3)
    (hb : Balanced w) (hw : Nonnegative w) :
    ∃ e : ℝ, -1 ≤ e ∧ e ≤ 1 ∧
      ∀ S i, i ∈ S → w S i = cycleRates e S i := by
  exact BalancedDeletion.three_site_nonnegative_classification w hb hw

theorem minimal_three_sites (n : ℕ) (hn : n ≤ 2) (w : Rates n)
    (hb : Balanced w) : Local w := by
  exact BalancedDeletion.minimal_three_sites n hn w hb

theorem cycle_pair_restriction (e : ℝ) :
    cycleRates e {0, 1} 0 = pairRates e Finset.univ 0 ∧
    cycleRates e {0, 1} 1 = pairRates e Finset.univ 1 ∧
    cycleRates e {0} 0 = pairRates e {0} 0 ∧
    cycleRates e {1} 1 = pairRates e {1} 1 := by
  exact BalancedDeletion.cycle_pair_restriction e

theorem pair_forward (e : ℝ) : IsForwardSolution (pairRates e) (pairLaw e) := by
  exact BalancedDeletion.pair_forward e

theorem pair_factorization_gap (e t : ℝ) :
    pairLaw e t ∅ - pairLaw e t {0} * pairLaw e t {1} /
      pairLaw e t Finset.univ =
    noEvent 2 t * e ^ 2 * (localFactor t) ^ 2 := by
  exact BalancedDeletion.pair_factorization_gap e t

theorem pair_factorization_fails (e t : ℝ) (he : e ≠ 0) (ht : 0 < t) :
    pairLaw e t ∅ ≠ pairLaw e t {0} * pairLaw e t {1} /
      pairLaw e t Finset.univ := by
  exact BalancedDeletion.pair_factorization_fails e t he ht

theorem factorable_nonlocal_family (e : ℝ) (hl : -1 < e) (hu : e < 1)
    (he : e ≠ 0) :
    Nonnegative (cycleRates e) ∧
    IsForwardSolution (cycleRates e) (iidLaw 3) ∧
    ¬ Local (cycleRates e) ∧
    (∀ S i, i ∈ S → outgoing (cycleRates e) (S.erase i) -
      outgoing (cycleRates e) S = -1) ∧
    (∀ t S, iidLaw 3 t S = noEvent 3 t *
      ∏ i ∈ Sᶜ, (iidLaw 3 t (Finset.univ.erase i) / noEvent 3 t)) := by
  exact BalancedDeletion.factorable_nonlocal_family e hl hu he

theorem layout_code :
    (∀ x y : Layout, layoutLength x = layoutLength y → x = y) ∧
    (∀ n : Fin 12, 3 ≤ n.val → ∃ x : Layout, layoutLength x = n.val) ∧
    (∀ (r : Region) (b : Bool), layoutLength (none,r) =
      layoutLength (some b,r) + cutSize (some b) ∧
      layoutLength (r,none) = layoutLength (r,some b) + 3*cutSize (some b)) := by
  exact BalancedDeletion.layout_code

theorem cut_unit (e : ℝ) (r : Region) : ∑ b, cutRate e r b = 1 := by
  exact BalancedDeletion.cut_unit e r

theorem cut_positive (e : ℝ) (hl : -1 < e) (hu : e < 1) (r : Region) (b : Bool) :
    0 < cutRate e r b ∧ 0 < cutRate (-e) r b := by
  exact BalancedDeletion.cut_positive e hl hu r b

theorem cut_nonlocal (e : ℝ) (he : e ≠ 0) : ¬ RateLocal e := by
  exact BalancedDeletion.cut_nonlocal e he

theorem layout_increment (e : ℝ) (r : Region) (b : Bool) :
    layoutExit e (some b, r) - layoutExit e (none, r) = -1 ∧
    layoutExit e (r, some b) - layoutExit e (r, none) = -1 := by
  exact BalancedDeletion.layout_increment e r b

theorem order_cancellation (e : ℝ) (i j : Bool) :
    cutRate e none i * cutRate (-e) (some i) j +
      cutRate (-e) none j * cutRate e (some j) i =
      2 * cutRate e none i * cutRate (-e) none j := by
  exact BalancedDeletion.order_cancellation e i j

theorem layout_forward (e : ℝ) (x : Layout) : LayoutSolution e x (fun t => layoutLaw e t x) := by
  exact BalancedDeletion.layout_forward e x

theorem layout_unique (e : ℝ) (x : Layout) (p q : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (hq : LayoutSolution e x q) : p = q := by
  exact BalancedDeletion.layout_unique e x p q hp hq

theorem layout_normalized (e t : ℝ) (x : Layout) :
    ∑ y, layoutLaw e t x y = 1 := by
  exact BalancedDeletion.layout_normalized e t x

theorem layout_nonneg (e t : ℝ) (hl : -1 < e) (hu : e < 1) (ht : 0 ≤ t)
    (x y : Layout) : 0 ≤ layoutLaw e t x y := by
  exact BalancedDeletion.layout_nonneg e t hl hu ht x y

theorem layout_diagonal (e t : ℝ) (x : Layout) :
    layoutLaw e t x x = Real.exp (-(layoutExit e x)*t) := by
  exact BalancedDeletion.layout_diagonal e t x

theorem layout_factorization (e t : ℝ) (x y : Layout) :
    layoutLaw e t x y = layoutLaw e t x x *
      (layoutLaw e t x (y.1,x.2) / layoutLaw e t x x) *
      (layoutLaw e t x (x.1,y.2) / layoutLaw e t x x) := by
  exact BalancedDeletion.layout_factorization e t x y

theorem uniform_counterexample (e : ℝ) (hl : -1 < e) (hu : e < 1) (he : e ≠ 0) :
    ¬ RateLocal e ∧
    (∀ r b, 0 < cutRate e r b ∧ 0 < cutRate (-e) r b) ∧
    (∀ x, LayoutSolution e x (fun t => layoutLaw e t x)) ∧
    (∀ x p, LayoutSolution e x p → ∀ t y, p t y = p t x *
      (p t (y.1,x.2) / p t x) * (p t (x.1,y.2) / p t x)) := by
  exact BalancedDeletion.uniform_counterexample e hl hu he

theorem alignment_product (e : ℝ) (x : Layout) (p : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (t : ℝ) (a b : ℕ) :
    alignmentLaw x (p t) a b = alignmentLaw x (p t) 0 0 *
      (alignmentLaw x (p t) a 0 / alignmentLaw x (p t) 0 0) *
      (alignmentLaw x (p t) 0 b / alignmentLaw x (p t) 0 0) := by
  exact BalancedDeletion.alignment_product e x p hp t a b

theorem double_deletion (e t : ℝ) (ht : 0 < t) (i j : Bool) :
    alignmentLaw (none,none) (layoutLaw e t (none,none))
      (cutSize (some i)) (3*cutSize (some j)) =
        (1-Real.exp (-t))^2/4 ∧ 0 < (1-Real.exp (-t))^2/4 := by
  exact BalancedDeletion.double_deletion e t ht i j

theorem mask_product (n : ℕ) (e : ℝ) (x : Layout) (p : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (t : ℝ) (D : Finset Run) (hd : DistinctEnds D) :
    maskLaw n x (p t) D = p t x * ∏ g ∈ D, (maskLaw n x (p t) {g} / p t x) := by
  exact BalancedDeletion.mask_product n e x p hp t D hd

theorem inert_layout (e t : ℝ) (n : ℕ) (hn : n < 3 ∨ 11 < n) (D : Finset Run) :
    maskLaw n (some false,some false) (layoutLaw e t (some false,some false)) D =
      if D = ∅ then 1 else 0 := by
  exact BalancedDeletion.inert_layout e t n hn D

end BalancedDeletionChallenge
