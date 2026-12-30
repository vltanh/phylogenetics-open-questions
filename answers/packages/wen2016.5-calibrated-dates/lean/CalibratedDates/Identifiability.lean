module

public import CalibratedDates.Coalescent

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory Real

variable {p q : Gall} {s : ℕ}

private theorem stamp_strict {β t u : ℝ} (hb : 0 < β) (h : t < u) :
    stamp β u < stamp β t :=
  exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (by linarith))

private theorem stamp_inj {β t u : ℝ} (hb : 0 < β) (h : stamp β t = stamp β u) :
    t = u := mul_left_cancel₀ (neg_ne_zero.mpr hb.ne') (exp_injective h)

theorem identify_clock {β γ x y a b : ℝ} (hb : 0 < β) (hg : 0 < γ) (hx : 0 < x)
    (ha : (1+β)*a = x) (ha' : (1+γ)*a = y)
    (hb₁ : (1+2*β)*b = x^2) (hb₂ : (1+2*γ)*b = y^2) :
    β = γ ∧ x = y := by
  have hp : 0 < a := pos_of_mul_pos_right (ha.symm ▸ hx) (by positivity)
  have he : (β-γ)*(β+γ+2*β*γ)*a^2 = 0 := by
    rw [← ha] at hb₁
    rw [← ha'] at hb₂
    linear_combination (1+2*β) * hb₂ - (1+2*γ) * hb₁
  have h₀ := (mul_eq_zero.mp he).resolve_right (by positivity)
  have h := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (by positivity))
  exact ⟨h,ha.symm.trans (h.symm ▸ ha')⟩

theorem identify_parent {β r t t' g g' : ℝ} (hb : 0 < β) (ht : t < r)
    (hg : 0 < g) (h₁ : affineMoment β r t g 1 = affineMoment β r t' g' 1)
    (h₂ : affineMoment β r t g 2 = affineMoment β r t' g' 2) :
    t = t' ∧ g = g' := by
  have hp := sub_pos.mpr (stamp_strict hb ht)
  simp only [affineMoment, pow_one] at h₁ h₂
  have he : (stamp β t - stamp β t') * (g * (stamp β t - stamp β r)) = 0 := by
    linear_combination h₂ - (stamp β t' + stamp β r)*h₁
  have heq := stamp_inj hb (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (mul_pos hg hp).ne'))
  subst t'
  have hz : (g-g')*(stamp β t-stamp β r) = 0 := by linear_combination h₁
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')⟩

theorem delay_decreases {β r g u v : ℝ} (hb : 0 < β) (hg : 0 < g) (h1 : g < 1)
    (huv : u < v) (hvr : v < r) : delay β r v g < delay β r u g := by
  have he : exp (-v) < exp (-u) := exp_lt_exp.mpr (neg_lt_neg huv)
  have hp : 0 < splitChance g := mul_pos (by positivity) (sub_pos.mpr h1)
  unfold delay
  exact mul_lt_mul' (mul_lt_mul_of_pos_left he hp).le
    (by linarith [stamp_strict hb huv]) (sub_pos.mpr (stamp_strict hb hvr)).le
    (mul_pos hp (exp_pos _))

private theorem earliest {β r t g : ℝ} (hb : 0 < β) (hg : 0 < g) (ht : 0 ≤ t) (htr : t < r) :
    meet β r (laplace 1) < sister β r t g (laplace 1) := by
  have h₁ := meet_transform hb (ht.trans htr.le) 1
  have h₂ := sister_transform (g := g) hb (ht.trans htr.le) ht 1
  simp only [Nat.cast_one, one_mul, pow_one, affineMoment] at h₁ h₂
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+β by positivity)
  rw [h₁,h₂]
  linarith [mul_pos hg (sub_pos.mpr (stamp_strict hb htr))]

theorem basal_minimal (h : Allowed p) :
    moment p .parents 1 < moment p .first 1 ∧ moment p .parents 1 < moment p .second 1 :=
  ⟨earliest h.factor h.split (h.young.trans h.leftAge).le h.leftRoot,
   earliest h.factor (sub_pos.mpr h.interior) (h.young.trans h.rightAge).le h.rightRoot⟩

end CalibratedDates
