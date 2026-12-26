module
public import RatioObstruction.Main

/-! Exact statement aliases. This module does not import the Challenge. -/
public section
namespace RatioObstructionChallenge
open RatioObstruction

theorem seed_deficit_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hH : 0 ≤ 4*p^2-p*q-2*q^2) (c : Fin 6 → Bool) :
    0 ≤ seedDeficit p q c := by
  exact RatioObstruction.seed_deficit_nonneg p q hp hq hH c

theorem seed_deficit_zero (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hH : 0 < 4*p^2-p*q-2*q^2) (c : Fin 6 → Bool) :
    seedDeficit p q c = 0 ↔ CoreSpecial c := by
  exact RatioObstruction.seed_deficit_zero p q hp hq hH c

theorem sharp_threshold (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    seedGood p q seedRival / seedBad p q seedRival ≤
      seedGood p q seedTarget / seedBad p q seedTarget ↔
      0 ≤ 4*p^2-p*q-2*q^2 := by
  exact RatioObstruction.sharp_threshold p q hp hq

theorem unique_ratio {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) (c : Taxon t a b → Bool)
    (hc : Nontrivial c) :
    actualGood c / actualBad c ≤ (4*(a:ℝ)*b+(a:ℝ)^2)/(a:ℝ)^2 ∧
    (actualGood c / actualBad c = (4*(a:ℝ)*b+(a:ℝ)^2)/(a:ℝ)^2 ↔ IsTarget c) := by
  exact RatioObstruction.unique_ratio ht ha hb h c hc

theorem compatible_family (t a b : ℕ) :
    CompatibleSystem (@sourceSplit t a b) ∧
    ∀ r : Record t a b, Displays sourceSplit (input r) := by
  exact RatioObstruction.compatible_family t a b

theorem thin_family (t a b : ℕ) : @Thin t a b := by
  exact RatioObstruction.thin_family t a b

theorem active_family {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    @AllActive t a b := by
  exact RatioObstruction.active_family ht ha hb

theorem forced_agreement {t a b : ℕ} {E : Type*} (S : E → Taxon t a b → Bool)
    (hS : CompatibleSystem S) (he : ∃ e, S e = target) : agreement S = 2*t*a*b := by
  exact RatioObstruction.forced_agreement S hS he

theorem every_order (n : ℕ) (hn : 6 ≤ n) :
    Fintype.card (Taxon (n-5) 1 1) = n ∧
    Fintype.card (Record (n-5) 1 1) = 3*(n-5) ∧
    @Thin (n-5) 1 1 ∧ @AllActive (n-5) 1 1 ∧
    agreement (@sourceSplit (n-5) 1 1) = 3*(n-5) ∧
    (∀ c : Taxon (n-5) 1 1 → Bool, Nontrivial c →
      actualGood c / actualBad c ≤ 5 ∧
      (actualGood c / actualBad c = 5 ↔ IsTarget c)) ∧
    (∀ (E : Type) (S : E → Taxon (n-5) 1 1 → Bool),
      CompatibleSystem S → (∃ e, S e = target) → agreement S = 2*(n-5)) := by
  exact RatioObstruction.every_order n hn

theorem pell_invariant (k : ℕ) :
    4 * (pell k).2 ^ 2 =
      (pell k).1 * (pell k).2 + 2 * (pell k).1 ^ 2 + 1 := by
  exact RatioObstruction.pell_invariant k

theorem pell_growth (k : ℕ) : k + 3 ≤ width k := by
  exact RatioObstruction.pell_growth k

theorem ratio_error (k : ℕ) :
    0 < pellRatio k - limitingConstant ∧
      pellRatio k - limitingConstant < 2 / (5 * (width k : ℝ) ^ 2) := by
  exact RatioObstruction.ratio_error k

theorem ratios_approach (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, pellRatio k < limitingConstant + ε := by
  exact RatioObstruction.ratios_approach ε hε

theorem forced_fraction (t a b : ℕ) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    ((2*t*a*b:ℕ):ℝ) / ((t*a*(a+2*b):ℕ):ℝ) = 2*(b:ℝ)/((a:ℝ)+2*b) := by
  exact RatioObstruction.forced_fraction t a b ht ha hb

theorem pell_instances (k : ℕ) :
    @Thin 1 (pell k).1 (pell k).2 ∧
    @AllActive 1 (pell k).1 (pell k).2 ∧
    CompatibleSystem (@sourceSplit 1 (pell k).1 (pell k).2) ∧
    (∀ r : Record 1 (pell k).1 (pell k).2, Displays sourceSplit (input r)) ∧
    (0 < 4*((pell k).2:ℝ)^2-((pell k).1:ℝ)*(pell k).2-2*((pell k).1:ℝ)^2) ∧
    (((2*1*(pell k).1*(pell k).2:ℕ):ℝ) /
      ((1*(pell k).1*((pell k).1+2*(pell k).2):ℕ):ℝ) = pellRatio k) := by
  exact RatioObstruction.pell_instances k

theorem decision_share (S V D : ℝ) (h : 2 * V + D = 0 ∨
    2 * (2 * V + D) ≤ 4 * S + 2 * V + 2 * D)
    (hD : 0 ≤ D) (hS : 0 ≤ S) : S + V ≤ 3 * S := by
  exact RatioObstruction.decision_share S V D h hD hS

theorem color_energy (r s t gu bu gv bv : ℝ) (hs : s * (r + 1) = r - 1) :
    gu + 2*t + s*(2*t-gv) - r*(bu + t - (2*s-1)*(t-bv)) =
      (gu-2*bu) - (r-2)*bu - s*(gv-2*bv) - (r-2)*bv := by
  exact RatioObstruction.color_energy r s t gu bu gv bv hs

theorem sibling_energy (a b z A B c : ℝ) :
    ((2*(A+B+(a-b)^2) + 2*(A+(a-z)^2) - 2*(2*A*(1+c)+B+(b-z)^2)) +
     (2*(B+A+(b-a)^2) + 2*(B+(b-z)^2) - 2*(2*B*(1+c)+A+(a-z)^2))) / 2 =
       2*(a-b)^2 - 2*c*(A+B) := by
  exact RatioObstruction.sibling_energy a b z A B c

theorem variance_budget (d : ℕ) (V e : ℕ → ℝ)
    (h : ∀ i < d, e i = 8 * (V i - V (i+1))) (hv : 0 ≤ V d) :
    ∑ i ∈ Finset.range d, e i ≤ 8 * V 0 := by
  exact RatioObstruction.variance_budget d V e h hv

theorem sharp_certificate (r s a b gu bu gv bv t : ℝ)
    (hs : s*(r+1) = r-1) (hp : 0 < s) (ha : a < r-2) (hb : s*b < r-2)
    (hu : gu-2*bu ≤ a*bu) (hv : -(b*bv) ≤ gv-2*bv)
    (pu : 0 ≤ bu) (pv : 0 ≤ bv)
    (hcut : 0 ≤ gu + 2*t + s*(2*t-gv) - r*(bu + t - (2*s-1)*(t-bv))) :
    bu = 0 ∧ bv = 0 := by
  exact RatioObstruction.sharp_certificate r s a b gu bu gv bv t hs hp ha hb hu hv pu pv hcut

theorem third_limit (k : ℕ) (hk : 0 < k) :
    let r := 2 + 1/(k:ℝ)
    let s := ((k:ℝ)+1)/(3*k+1)
    s*(r+1) = r-1 ∧ 1/3 < s ∧ s < 1/3 + 1/(k:ℝ) ∧
    8/(9*(k:ℝ)) < r-2 ∧ s*(4/(9*(k:ℝ))) < r-2 := by
  exact RatioObstruction.third_limit k hk

end RatioObstructionChallenge
