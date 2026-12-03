import InformationBudget.Defs

open scoped BigOperators
open Filter

namespace InformationBudgetChallenge
open InformationBudget
noncomputable section

theorem common_group_shift {L E G : Type*} [DecidableEq E] [AddCommGroup G]
    (paths : L → Finset E) (root shift : G) (increments : E → G) (e : E) (l : L) :
    tips paths root (addNoise increments e shift) l =
      tips paths root increments l + (if e ∈ paths l then shift else 0) := by
  sorry

theorem information_contraction {X Y : Type*} [Fintype X] [Fintype Y]
    (k : X → Y → ℝ) (p g : Mass X)
    (hk : stochastic k) (hp : positiveMass p) (hkp : positiveMass (channel k p)) :
    fisher (channel k p) (channel k g) ≤ fisher p g := by
  sorry

theorem one_path_root_distance {X : Type*} [Fintype X]
    (path gradient : ℝ → Mass X) (L : ℝ)
    (hl : 0 ≤ L)
    (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, positiveMass (path t))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      HasDerivWithinAt (fun s => path s x) (gradient t x) (Set.Icc 0 1) t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, fisher (path t) (gradient t) ≤ 4 * L^2) :
    rootDistance (path 1) (path 0) ≤ L := by
  sorry

theorem iid_tv_bound {X : Type*} [Fintype X] (n : ℕ)
    (p q : Mass X) (hp : probability p) (hq : probability q) :
    tv (iid n p) (iid n q) ≤ Real.sqrt n * rootDistance p q := by
  sorry

theorem null_posterior_bound {T X : Type*} [Fintype T] [Fintype X]
    (w : Mass T) (m : T → Mass X) (common : Mass X)
    (hw : probability w) (hm : ∀ t, probability (m t))
    (hc : probability common) (hz : ∀ x, 0 < mix w m x) :
    (∑ x, common x * tv (posterior w m x) w) ≤
      3 * ∑ t, w t * tv (m t) common := by
  sorry

theorem equal_edge_budget {E : Type*} [Fintype E] (n : ℕ) (c gamma : ℝ)
    (bound : E → ℝ) (hq : 0 < Fintype.card E) (hb : ∀ e, 0 < bound e) :
    (∑ e, Real.sqrt (bound e) * scale c n (Fintype.card E) gamma (bound e)) =
      c * Real.rpow (n : ℝ) (-gamma) := by
  sorry

theorem finite_parameter_calibration {T A X : Type*}
    [Fintype T] [Fintype A] [Fintype X] (n : ℕ)
    (w : Mass T) (prior : T → Mass A) (p : T → A → Mass X)
    (common : Mass X) (cost : T → A → ℝ) (budget : ℝ)
    (hw : probability w) (hc : positiveMass common)
    (ha : ∀ t, probability (prior t)) (hp : ∀ t a, positiveMass (p t a))
    (hedge : ∀ t a, rootDistance (p t a) common ≤ cost t a / 2)
    (hbudget : ∀ t, ∑ a, prior t a * cost t a ≤ budget) :
    let predictive := fun t => mix (prior t) (fun a => iid n (p t a))
    (∑ xs, iid n common xs * tv (posterior w predictive xs) w) ≤
      min 1 (3 * Real.sqrt n * budget / 2) := by
  sorry

theorem separated_odds (logOdds : ℕ → ℝ) (penalty gap gamma : ℝ)
    (hg : 0 < gap) (hgamma : gamma < 1)
    (h : ∀ᶠ n in atTop, logOdds n ≤
           penalty * Real.rpow (n : ℝ) gamma - gap * (n : ℝ)) :
    Tendsto (fun n => Real.exp (logOdds n)) atTop (nhds 0) := by
  sorry

end
end InformationBudgetChallenge
