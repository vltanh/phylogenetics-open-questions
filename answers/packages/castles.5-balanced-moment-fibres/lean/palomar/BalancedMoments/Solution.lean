module
public import Mathlib

@[expose] public noncomputable section
open Filter Topology
namespace BalancedMomentsChallenge

/-! The published balanced-quartet conditional first-moment model of
Tabatabaee--Zhang--Warnow--Mirarab (2023), in survival coordinates. -/


@[ext] structure Parameters where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  la : ℝ
  lb : ℝ
  lc : ℝ
  ld : ℝ

def Valid (p : Parameters) : Prop :=
  0 < p.x ∧ p.x < 1 ∧ 0 < p.y ∧ p.y < 1 ∧
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧
  0 < p.la ∧ 0 < p.lb ∧ 0 < p.lc ∧ 0 < p.ld

def H (x : ℝ) : ℝ := x - 1 - Real.log x
def survival (p : Parameters) : ℝ := p.x * p.y
def denominator (p : Parameters) : ℝ := 3 - 2 * survival p
def leftLength (p : Parameters) : ℝ := -Real.log p.x * p.a
def rightLength (p : Parameters) : ℝ := -Real.log p.y * p.b
def internalLength (p : Parameters) : ℝ := leftLength p + rightLength p
def nonmatchA (p : Parameters) : ℝ := p.la + leftLength p + 2 * p.c / 3
def nonmatchB (p : Parameters) : ℝ := p.lb + leftLength p + 2 * p.c / 3
def nonmatchC (p : Parameters) : ℝ := p.lc + rightLength p + 2 * p.c / 3
def nonmatchD (p : Parameters) : ℝ := p.ld + rightLength p + 2 * p.c / 3
def deltaA (p : Parameters) : ℝ :=
  (-3 * p.a * H p.x + p.c * (3 * p.x - survival p - 2)) / denominator p
def deltaC (p : Parameters) : ℝ :=
  (-3 * p.b * H p.y + p.c * (3 * p.y - survival p - 2)) / denominator p
def deltaI (p : Parameters) : ℝ :=
  (3 * p.a * H p.x + 3 * p.b * H p.y +
    3 * p.c * (survival p - p.x - p.y + 1)) / denominator p

@[ext] structure Means where
  ni : ℝ
  mi : ℝ
  na : ℝ
  ma : ℝ
  nb : ℝ
  mb : ℝ
  nc : ℝ
  mc : ℝ
  nd : ℝ
  md : ℝ

def means (p : Parameters) : Means where
  ni := p.c
  mi := p.c + deltaI p
  na := nonmatchA p
  ma := nonmatchA p + deltaA p
  nb := nonmatchB p
  mb := nonmatchB p + deltaA p
  nc := nonmatchC p
  mc := nonmatchC p + deltaC p
  nd := nonmatchD p
  md := nonmatchD p + deltaC p

def recoveredRatio (m : Means) : ℝ :=
  (m.mi - m.ni + (m.ma - m.na) + (m.mc - m.nc)) / m.ni
def recoveredSurvival (m : Means) : ℝ :=
  (3 * recoveredRatio m + 1) / (2 * recoveredRatio m + 1)

def rateA (p : Parameters) (z : ℝ) : ℝ :=
  (p.c * (3 * z - survival p - 2) - denominator p * deltaA p) / (3 * H z)
def rateB (p : Parameters) (z : ℝ) : ℝ :=
  (p.c * (3 * (survival p / z) - survival p - 2) -
    denominator p * deltaC p) / (3 * H (survival p / z))

def reconstruct (p : Parameters) (z : ℝ) : Parameters where
  x := z
  y := survival p / z
  a := rateA p z
  b := rateB p z
  c := p.c
  la := nonmatchA p - (-Real.log z * rateA p z) - 2 * p.c / 3
  lb := nonmatchB p - (-Real.log z * rateA p z) - 2 * p.c / 3
  lc := nonmatchC p - (-Real.log (survival p / z) * rateB p z) - 2 * p.c / 3
  ld := nonmatchD p - (-Real.log (survival p / z) * rateB p z) - 2 * p.c / 3

def logTwo : ℝ := Real.log 2
def shortH : ℝ := logTwo - 1 / 2
def longH : ℝ := 2 * logTwo - 3 / 4

def base (a b : ℝ) : Parameters where
  x := 1 / 2
  y := 1 / 4
  a := a
  b := b
  c := 1
  la := 30
  lb := 30
  lc := 30
  ld := 30

def swappedA (a : ℝ) : ℝ := (a * shortH - 1 / 4) / longH
def swappedB (b : ℝ) : ℝ := (b * longH + 1 / 4) / shortH

def swapped (a b : ℝ) : Parameters where
  x := 1 / 4
  y := 1 / 2
  a := swappedA a
  b := swappedB b
  c := 1
  la := 30 + logTwo * a - 2 * logTwo * swappedA a
  lb := 30 + logTwo * a - 2 * logTwo * swappedA a
  lc := 30 + 2 * logTwo * b - logTwo * swappedB b
  ld := 30 + 2 * logTwo * b - logTwo * swappedB b

structure Weights where
  wa : ℝ
  wb : ℝ
  wc : ℝ
  wd : ℝ
  wi : ℝ

def linearLength (w : Weights) (p : Parameters) : ℝ :=
  w.wa * p.la + w.wb * p.lb + w.wc * p.lc + w.wd * p.ld +
    w.wi * internalLength p

def MomentDetermined (w : Weights) : Prop :=
  ∀ p r : Parameters, Valid p → Valid r → means p = means r →
    linearLength w p = linearLength w r

open Filter Topology

theorem H_pos {x : ℝ} (hx : 0 < x) (h1 : x < 1) : 0 < H x := by
  have := Real.log_lt_sub_one_of_pos hx (ne_of_lt h1)
  dsimp [H]
  linarith

theorem survival_bounds {p : Parameters} (hp : Valid p) :
    0 < survival p ∧ survival p < p.x ∧ survival p < 1 := by
  rcases hp with ⟨hx, hx1, hy, hy1, _⟩
  have hxy : p.x * p.y < p.x := by nlinarith [mul_pos hx (sub_pos.mpr hy1)]
  exact ⟨mul_pos hx hy, hxy, hxy.trans hx1⟩

theorem denominator_pos {p : Parameters} (hp : Valid p) : 0 < denominator p := by
  have := (survival_bounds hp).2.2
  dsimp [denominator]
  linarith

theorem difference_identity (p : Parameters) :
    deltaI p + deltaA p + deltaC p =
      p.c * (survival p - 1) / denominator p := by
  dsimp [deltaI, deltaA, deltaC, denominator]
  ring

theorem published_internal_formula (p : Parameters) (hd : denominator p ≠ 0) :
    (means p).mi =
      (3 * p.x * (p.a - p.c) + p.c * survival p +
       3 * p.y * (p.b - p.c) +
       3 * (leftLength p + rightLength p - p.a - p.b + 2 * p.c)) /
      denominator p := by
  dsimp [means, deltaI, H, leftLength, rightLength]
  field_simp [hd]
  dsimp [denominator]
  ring

theorem published_terminal_formula (p : Parameters) (hd : denominator p ≠ 0) :
    (means p).ma = p.la +
      (survival p * (-6 * leftLength p - 7 * p.c) +
       9 * ((1 - p.x) * p.a + p.c * p.x)) / (3 * denominator p) := by
  dsimp [means, nonmatchA, deltaA, H, leftLength]
  field_simp [hd]
  dsimp [denominator]
  ring

theorem recovered_ratio (p : Parameters) (hc : p.c ≠ 0) :
    recoveredRatio (means p) = (survival p - 1) / denominator p := by
  calc
    recoveredRatio (means p) = (deltaI p + deltaA p + deltaC p) / p.c := by
      dsimp [recoveredRatio, means]
      ring
    _ = (p.c * (survival p - 1) / denominator p) / p.c := by
      rw [difference_identity]
    _ = (survival p - 1) / denominator p := by
      field_simp [hc]

theorem recovered_survival {p : Parameters} (hp : Valid p) :
    recoveredSurvival (means p) = survival p := by
  have hc : p.c ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.1
  have hd : denominator p ≠ 0 := ne_of_gt (denominator_pos hp)
  have he : 2 * ((survival p - 1) / denominator p) + 1 = 1 / denominator p := by
    field_simp [hd]
    dsimp [denominator]
    ring
  unfold recoveredSurvival
  rw [recovered_ratio p hc, he]
  field_simp [hd]
  dsimp [denominator]
  ring

theorem recovered_ratio_bounds {p : Parameters} (hp : Valid p) :
    -(1 : ℝ) / 3 < recoveredRatio (means p) ∧ recoveredRatio (means p) < 0 := by
  rw [recovered_ratio p (ne_of_gt hp.2.2.2.2.2.2.1)]
  have hq := survival_bounds hp
  have hd := denominator_pos hp
  constructor
  · apply (lt_div_iff₀ hd).2
    dsimp [denominator]
    nlinarith
  · exact div_neg_of_neg_of_pos (sub_neg.mpr hq.2.2) hd

theorem same_means_iff {p r : Parameters} (hp : Valid p) (hr : Valid r) :
    means p = means r ↔
      p.c = r.c ∧ survival p = survival r ∧
      deltaA p = deltaA r ∧ deltaC p = deltaC r ∧
      nonmatchA p = nonmatchA r ∧ nonmatchB p = nonmatchB r ∧
      nonmatchC p = nonmatchC r ∧ nonmatchD p = nonmatchD r := by
  constructor
  · intro h
    have hc := congrArg Means.ni h
    have hma := congrArg Means.ma h
    have hna := congrArg Means.na h
    have hmc := congrArg Means.mc h
    have hnc := congrArg Means.nc h
    have hq := congrArg recoveredSurvival h
    rw [recovered_survival hp, recovered_survival hr] at hq
    refine ⟨hc, hq, ?_, ?_, hna, congrArg Means.nb h, hnc, congrArg Means.nd h⟩
    · change nonmatchA p + deltaA p = nonmatchA r + deltaA r at hma
      change nonmatchA p = nonmatchA r at hna
      linarith
    · change nonmatchC p + deltaC p = nonmatchC r + deltaC r at hmc
      change nonmatchC p = nonmatchC r at hnc
      linarith
  · rintro ⟨hc, hq, ha, hb, hna, hnb, hnc, hnd⟩
    have hi : deltaI p = deltaI r := by
      have hp' := difference_identity p
      have hr' := difference_identity r
      rw [hc, hq, show denominator p = denominator r by simp [denominator, hq], ha, hb] at hp'
      linarith
    apply Means.ext <;> simp only [means, hc, hi, ha, hb, hna, hnb, hnc, hnd]

theorem reconstruct_survival (p : Parameters) {z : ℝ} (hz : z ≠ 0) :
    survival (reconstruct p z) = survival p := by
  dsimp [survival, reconstruct]
  field_simp [hz]

theorem reconstruct_domain {p : Parameters} (hp : Valid p) {z : ℝ}
    (hz : survival p < z) (hz1 : z < 1) :
    0 < z ∧ 0 < survival p / z ∧ survival p / z < 1 := by
  have hq := (survival_bounds hp).1
  have hzp := hq.trans hz
  exact ⟨hzp, div_pos hq hzp, (div_lt_one hzp).2 hz⟩

theorem reconstruct_deltaA {p : Parameters} (hp : Valid p) {z : ℝ}
    (hz : survival p < z) (hz1 : z < 1) :
    deltaA (reconstruct p z) = deltaA p := by
  have hd := ne_of_gt (denominator_pos hp)
  have hzp := (reconstruct_domain hp hz hz1).1
  have hh := ne_of_gt (H_pos hzp hz1)
  have hq := reconstruct_survival p (ne_of_gt hzp)
  have hD : denominator (reconstruct p z) = denominator p := by
    simp only [denominator, hq]
  change (-3 * rateA p z * H z +
    p.c * (3 * z - survival (reconstruct p z) - 2)) /
      denominator (reconstruct p z) = deltaA p
  rw [hD, hq]
  dsimp only [rateA]
  field_simp [hh, hd]
  ring

theorem reconstruct_deltaC {p : Parameters} (hp : Valid p) {z : ℝ}
    (hz : survival p < z) (hz1 : z < 1) :
    deltaC (reconstruct p z) = deltaC p := by
  have hd := ne_of_gt (denominator_pos hp)
  rcases reconstruct_domain hp hz hz1 with ⟨hzp, hyp, hy1⟩
  have hh := ne_of_gt (H_pos hyp hy1)
  have hq := reconstruct_survival p (ne_of_gt hzp)
  have hD : denominator (reconstruct p z) = denominator p := by
    simp only [denominator, hq]
  change (-3 * rateB p z * H (survival p / z) +
    p.c * (3 * (survival p / z) - survival (reconstruct p z) - 2)) /
      denominator (reconstruct p z) = deltaC p
  rw [hD, hq]
  dsimp only [rateB]
  field_simp [hh, hd]
  ring

theorem reconstruct_nonmatches (p : Parameters) (z : ℝ) :
    nonmatchA (reconstruct p z) = nonmatchA p ∧
    nonmatchB (reconstruct p z) = nonmatchB p ∧
    nonmatchC (reconstruct p z) = nonmatchC p ∧
    nonmatchD (reconstruct p z) = nonmatchD p := by
  dsimp [nonmatchA, nonmatchB, nonmatchC, nonmatchD, reconstruct, leftLength, rightLength]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem reconstruct_means {p : Parameters} (hp : Valid p) {z : ℝ}
    (hz : survival p < z) (hz1 : z < 1) : means (reconstruct p z) = means p := by
  have hzp := (reconstruct_domain hp hz hz1).1
  have hq := reconstruct_survival p (ne_of_gt hzp)
  have ha := reconstruct_deltaA hp hz hz1
  have hb := reconstruct_deltaC hp hz hz1
  rcases reconstruct_nonmatches p z with ⟨hna, hnb, hnc, hnd⟩
  have hi : deltaI (reconstruct p z) = deltaI p := by
    have h := difference_identity (reconstruct p z)
    have h' := difference_identity p
    rw [ha, hb, hq, show denominator (reconstruct p z) = denominator p by simp [denominator, hq]] at h
    change deltaI (reconstruct p z) + deltaA p + deltaC p =
      p.c * (survival p - 1) / denominator p at h
    linarith
  apply Means.ext <;> simp only [means, hi, ha, hb, hna, hnb, hnc, hnd] <;> rfl

theorem reconstruct_self {p : Parameters} (hp : Valid p) : reconstruct p p.x = p := by
  have hx : p.x ≠ 0 := ne_of_gt hp.1
  have hy : survival p / p.x = p.y := by dsimp [survival]; field_simp [hx]
  have hhx := ne_of_gt (H_pos hp.1 hp.2.1)
  have hhy := ne_of_gt (H_pos hp.2.2.1 hp.2.2.2.1)
  have hd := ne_of_gt (denominator_pos hp)
  have ha : rateA p p.x = p.a := by
    dsimp [rateA, deltaA]
    field_simp [hhx, hd]
    ring
  have hb : rateB p p.x = p.b := by
    unfold rateB
    rw [hy]
    dsimp [deltaC]
    field_simp [hhy, hd]
    ring
  apply Parameters.ext <;>
    simp only [reconstruct, hy, ha, hb, nonmatchA, nonmatchB, nonmatchC, nonmatchD,
      leftLength, rightLength] <;> ring

theorem reconstruct_of_same_means {p r : Parameters} (hp : Valid p) (hr : Valid r)
    (hm : means p = means r) : reconstruct p r.x = r := by
  rcases (same_means_iff hp hr).1 hm with ⟨hc, hq, ha, hb, hna, hnb, hnc, hnd⟩
  have he : reconstruct p r.x = reconstruct r r.x := by
    simp only [reconstruct, rateA, rateB, denominator, hc, hq, ha, hb, hna, hnb, hnc, hnd]
  exact he.trans (reconstruct_self hr)

theorem complete_positive_fibre {p r : Parameters} (hp : Valid p) (hr : Valid r) :
    means p = means r ↔
      ∃ z : ℝ, survival p < z ∧ z < 1 ∧ reconstruct p z = r := by
  constructor
  · intro hm
    have hq := (same_means_iff hp hr).1 hm |>.2.1
    refine ⟨r.x, ?_, hr.2.1, reconstruct_of_same_means hp hr hm⟩
    rw [hq]
    exact (survival_bounds hr).2.1
  · rintro ⟨z, hz, hz1, he⟩
    rw [← he]
    exact (reconstruct_means hp hz hz1).symm

theorem fibre_coordinate_unique (p : Parameters) {z w : ℝ}
    (h : reconstruct p z = reconstruct p w) : z = w := by
  exact congrArg Parameters.x h

theorem reconstruction_locally_valid {p : Parameters} (hp : Valid p) :
    ∀ᶠ z in 𝓝 p.x, survival p < z ∧ z < 1 ∧ Valid (reconstruct p z) := by
  have hx := hp.1
  have hx1 := hp.2.1
  have hy := hp.2.2.1
  have hy1 := hp.2.2.2.1
  have hq := (survival_bounds hp).1
  have hqx := (survival_bounds hp).2.1
  have hself := reconstruct_self hp
  have hY : ContinuousAt (fun z : ℝ => survival p / z) p.x :=
    continuousAt_const.div continuousAt_id (ne_of_gt hx)
  have hYY : survival p / p.x = p.y := by dsimp [survival]; field_simp
  have hlog : ContinuousAt (fun z : ℝ => Real.log z) p.x := Real.continuousAt_log (ne_of_gt hx)
  have hlogY : ContinuousAt (fun z : ℝ => Real.log (survival p / z)) p.x :=
    hY.log (by rw [hYY]; exact ne_of_gt hy)
  have hH : ContinuousAt H p.x := by unfold H; fun_prop
  have hHY : ContinuousAt (fun z => H (survival p / z)) p.x := by unfold H; fun_prop
  have hHA : 3 * H p.x ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt (H_pos hx hx1))
  have hHB : 3 * H (survival p / p.x) ≠ 0 := by
    rw [hYY]
    exact mul_ne_zero (by norm_num) (ne_of_gt (H_pos hy hy1))
  have hA : ContinuousAt (rateA p) p.x := by unfold rateA; fun_prop
  have hB : ContinuousAt (rateB p) p.x := by unfold rateB; fun_prop
  have hLA : ContinuousAt (fun z => (reconstruct p z).la) p.x := by dsimp [reconstruct]; fun_prop
  have hLB : ContinuousAt (fun z => (reconstruct p z).lb) p.x := by dsimp [reconstruct]; fun_prop
  have hLC : ContinuousAt (fun z => (reconstruct p z).lc) p.x := by dsimp [reconstruct]; fun_prop
  have hLD : ContinuousAt (fun z => (reconstruct p z).ld) p.x := by dsimp [reconstruct]; fun_prop
  have hvalid : Valid (reconstruct p p.x) := hself.symm ▸ hp
  have ex0 := continuousAt_const.eventually_lt continuousAt_id hx
  have ex1 := continuousAt_id.eventually_lt continuousAt_const hx1
  have ey0 := continuousAt_const.eventually_lt hY (by rw [hYY]; exact hy)
  have ey1 := hY.eventually_lt continuousAt_const (by rw [hYY]; exact hy1)
  have ea := continuousAt_const.eventually_lt hA hvalid.2.2.2.2.1
  have eb := continuousAt_const.eventually_lt hB hvalid.2.2.2.2.2.1
  have ela := continuousAt_const.eventually_lt hLA hvalid.2.2.2.2.2.2.2.1
  have elb := continuousAt_const.eventually_lt hLB hvalid.2.2.2.2.2.2.2.2.1
  have elc := continuousAt_const.eventually_lt hLC hvalid.2.2.2.2.2.2.2.2.2.1
  have eld := continuousAt_const.eventually_lt hLD hvalid.2.2.2.2.2.2.2.2.2.2
  have eqx := continuousAt_const.eventually_lt continuousAt_id hqx
  filter_upwards [ex0, ex1, ey0, ey1, ea, eb, ela, elb, elc, eld, eqx]
    with z hxz hxz1 hyz hyz1 haz hbz hlaz hlbz hlcz hldz hqz
  exact ⟨hqz, hxz1, hxz, hxz1, hyz, hyz1, haz, hbz,
    hp.2.2.2.2.2.2.1, hlaz, hlbz, hlcz, hldz⟩

theorem open_fibre_interval {p : Parameters} (hp : Valid p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - p.x| < ε →
      Valid (reconstruct p z) ∧ means (reconstruct p z) = means p := by
  have he := reconstruction_locally_valid hp
  rcases Metric.mem_nhds_iff.mp he with ⟨ε, hε, hb⟩
  refine ⟨ε, hε, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.ball p.x ε := by simpa [Metric.mem_ball, Real.dist_eq] using hz
  rcases hb hz' with ⟨hqz, hz1, hv⟩
  exact ⟨hv, reconstruct_means hp hqz hz1⟩

theorem every_positive_point_ambiguous {p : Parameters} (hp : Valid p) :
    ∃ r : Parameters, Valid r ∧ means r = means p ∧ r ≠ p := by
  rcases open_fibre_interval hp with ⟨ε, hε, hall⟩
  let z := p.x + ε / 2
  have hz : |z - p.x| < ε := by dsimp [z]; rw [show p.x + ε / 2 - p.x = ε / 2 by ring, abs_of_pos (by positivity)]; linarith
  rcases hall z hz with ⟨hv, hm⟩
  refine ⟨reconstruct p z, hv, hm, ?_⟩
  intro he
  have hx := congrArg Parameters.x he
  change z = p.x at hx
  dsimp [z] at hx
  linarith

theorem log_two_bounds : (2 : ℝ) / 3 < logTwo ∧ logTwo < 1 := by
  constructor
  · have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
    norm_num [logTwo] at h ⊢
    exact h
  · have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    norm_num [logTwo] at h ⊢
    exact h

theorem h_bounds : (1 : ℝ) / 6 < shortH ∧ (7 : ℝ) / 12 < longH ∧
    longH = 2 * shortH + 1 / 4 := by
  have h := log_two_bounds.1
  dsimp [shortH, longH]
  constructor
  · linarith
  constructor
  · linarith
  ring

theorem log_half : Real.log ((1 : ℝ) / 2) = -logTwo := by
  simpa [logTwo, one_div] using Real.log_inv (2 : ℝ)

theorem log_quarter : Real.log ((1 : ℝ) / 4) = -2 * logTwo := by
  have hp := Real.log_pow (2 : ℝ) 2
  norm_num at hp
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, hp]
  dsimp [logTwo]
  ring

theorem base_valid {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Valid (base a b) := by
  dsimp [Valid, base]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, ha, hb,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem swap_left_change (a : ℝ) :
    2 * logTwo * swappedA a - logTwo * a =
      -logTwo * (a + 2) / (4 * longH) := by
  have hh : longH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.2.1)
  dsimp [swappedA]
  field_simp [hh]
  rw [h_bounds.2.2]
  ring

theorem swap_right_change (b : ℝ) :
    logTwo * swappedB b - 2 * logTwo * b =
      logTwo * (b + 1) / (4 * shortH) := by
  have hh : shortH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.1)
  dsimp [swappedB]
  field_simp [hh]
  rw [h_bounds.2.2]
  ring

theorem swapped_valid {a b : ℝ} (ha : 10 ≤ a) (ha1 : a ≤ 11)
    (hb : 10 ≤ b) (hb1 : b ≤ 11) : Valid (swapped a b) := by
  have hL := log_two_bounds
  have hA := h_bounds.1
  have hB := h_bounds.2.1
  have hLp : 0 < logTwo := by linarith
  have hAp : 0 < shortH := by linarith
  have hBp : 0 < longH := by linarith
  have hrateA : 0 < swappedA a := by
    apply div_pos _ hBp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (le_of_lt hAp)]
  have hrateB : 0 < swappedB b := by
    apply div_pos _ hAp
    nlinarith [mul_pos (by linarith : 0 < b) hBp]
  have hla : 0 < 30 + logTwo * a - 2 * logTwo * swappedA a := by
    have hi := swap_left_change a
    have hv : 0 < logTwo * (a + 2) / (4 * longH) := by positivity
    have hi' : 2 * logTwo * swappedA a - logTwo * a =
        -(logTwo * (a + 2) / (4 * longH)) := by
      rw [hi]
      ring
    linarith only [hi', hv]
  have hterm : logTwo * (b + 1) / (4 * shortH) < 30 := by
    apply (div_lt_iff₀ (by positivity : 0 < 4 * shortH)).2
    have ht := mul_lt_mul_of_pos_right hL.2 (by linarith : 0 < b + 1)
    nlinarith
  have hlc : 0 < 30 + 2 * logTwo * b - logTwo * swappedB b := by
    have hi := swap_right_change b
    linarith
  exact ⟨by norm_num [swapped], by norm_num [swapped], by norm_num [swapped],
    by norm_num [swapped], hrateA, hrateB, by norm_num [swapped], hla, hla, hlc, hlc⟩

theorem swapped_is_reconstruction (a b : ℝ) :
    swapped a b = reconstruct (base a b) (1 / 4) := by
  have hA : shortH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.1)
  have hB : longH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.2.1)
  have hhalf : H ((1 : ℝ) / 2) = shortH := by rw [H, log_half]; dsimp [shortH]; ring
  have hquarter : H ((1 : ℝ) / 4) = longH := by rw [H, log_quarter]; dsimp [longH]; ring
  have hra : rateA (base a b) (1 / 4) = swappedA a := by
    unfold rateA deltaA denominator survival
    norm_num [base, hhalf, hquarter]
    dsimp [swappedA]
    field_simp [hB]
    ring
  have hrb : rateB (base a b) (1 / 4) = swappedB b := by
    unfold rateB deltaC denominator survival
    norm_num [base, hhalf, hquarter]
    dsimp [swappedB]
    field_simp [hA]
    ring
  apply Parameters.ext <;>
    simp only [swapped, reconstruct, hra, hrb, nonmatchA, nonmatchB, nonmatchC,
      nonmatchD, leftLength, rightLength, log_half, log_quarter] <;>
      norm_num [base, survival, log_half, log_quarter] <;> ring

theorem swapped_same_means {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    means (swapped a b) = means (base a b) := by
  rw [swapped_is_reconstruction]
  exact reconstruct_means (base_valid ha hb) (by norm_num [survival, base]) (by norm_num)

theorem explicit_internal_gap :
    internalLength (base 10 10) < internalLength (swapped 10 10) := by
  have hL : 0 < logTwo := by have := log_two_bounds.1; linarith
  have hA : 0 < shortH := by have := h_bounds.1; linarith
  have hB : 0 < longH := by have := h_bounds.2.1; linarith
  have hchange : internalLength (swapped 10 10) - internalLength (base 10 10) =
      logTwo * (11 * longH - 12 * shortH) / (4 * shortH * longH) := by
    dsimp [internalLength, leftLength, rightLength, base, swapped]
    rw [log_half, log_quarter]
    have h1 := swap_left_change 10
    have h2 := swap_right_change 10
    calc
      -(-2 * logTwo) * swappedA 10 + -(-logTwo) * swappedB 10 -
          (-(-logTwo) * 10 + -(-2 * logTwo) * 10) =
          (2 * logTwo * swappedA 10 - logTwo * 10) +
          (logTwo * swappedB 10 - 2 * logTwo * 10) := by ring
      _ = -logTwo * (10 + 2) / (4 * longH) + logTwo * (10 + 1) / (4 * shortH) := by rw [h1, h2]
      _ = _ := by field_simp [ne_of_gt hA, ne_of_gt hB]; ring
  have hnum : 0 < 11 * longH - 12 * shortH := by rw [h_bounds.2.2]; linarith
  have hg : 0 < logTwo * (11 * longH - 12 * shortH) / (4 * shortH * longH) := by positivity
  linarith

theorem positive_length_counterexample :
    Valid (base 10 10) ∧ Valid (swapped 10 10) ∧
    means (base 10 10) = means (swapped 10 10) ∧
    internalLength (base 10 10) < internalLength (swapped 10 10) := by
  exact ⟨base_valid (by norm_num) (by norm_num),
    swapped_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (swapped_same_means (by norm_num) (by norm_num)).symm, explicit_internal_gap⟩

theorem linear_decomposition (w : Weights) (p : Parameters) :
    linearLength w p =
      w.wa * (nonmatchA p - 2 * p.c / 3) +
      w.wb * (nonmatchB p - 2 * p.c / 3) +
      w.wc * (nonmatchC p - 2 * p.c / 3) +
      w.wd * (nonmatchD p - 2 * p.c / 3) +
      (w.wi - w.wa - w.wb) * leftLength p +
      (w.wi - w.wc - w.wd) * rightLength p := by
  dsimp [linearLength, nonmatchA, nonmatchB, nonmatchC, nonmatchD, internalLength]
  ring

theorem linear_gap (w : Weights) (a b : ℝ) :
    linearLength w (swapped a b) - linearLength w (base a b) =
      (w.wi - w.wa - w.wb) * (-logTwo * (a + 2) / (4 * longH)) +
      (w.wi - w.wc - w.wd) * (logTwo * (b + 1) / (4 * shortH)) := by
  have h1 := swap_left_change a
  have h2 := swap_right_change b
  dsimp [linearLength, internalLength, leftLength, rightLength, swapped, base]
  rw [log_half, log_quarter]
  calc
    _ = (w.wi - w.wa - w.wb) * (2 * logTwo * swappedA a - logTwo * a) +
        (w.wi - w.wc - w.wd) * (logTwo * swappedB b - 2 * logTwo * b) := by ring
    _ = _ := by rw [h1, h2]

theorem moment_determined_iff (w : Weights) :
    MomentDetermined w ↔ w.wi = w.wa + w.wb ∧ w.wi = w.wc + w.wd := by
  constructor
  · intro h
    have hz (a b : ℝ) (ha : 10 ≤ a) (ha1 : a ≤ 11) (hb : 10 ≤ b) (hb1 : b ≤ 11) :
        (w.wi - w.wa - w.wb) * (-logTwo * (a + 2) / (4 * longH)) +
        (w.wi - w.wc - w.wd) * (logTwo * (b + 1) / (4 * shortH)) = 0 := by
      have he := h (base a b) (swapped a b)
        (base_valid (by linarith) (by linarith)) (swapped_valid ha ha1 hb hb1)
        (swapped_same_means (by linarith) (by linarith)).symm
      have hg := linear_gap w a b
      linarith
    have h00 := hz 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h10 := hz 11 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h01 := hz 10 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hA : shortH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.1)
    have hB : longH ≠ 0 := ne_of_gt (lt_trans (by norm_num) h_bounds.2.1)
    have hL : logTwo ≠ 0 := ne_of_gt (lt_trans (by norm_num) log_two_bounds.1)
    have hα : logTwo * (w.wi - w.wa - w.wb) / (4 * longH) = 0 := by
      linear_combination h00 - h10
    have hβ : logTwo * (w.wi - w.wc - w.wd) / (4 * shortH) = 0 := by
      linear_combination h01 - h00
    have hnα : logTwo * (w.wi - w.wa - w.wb) = 0 := by
      have := (div_eq_iff (mul_ne_zero (by norm_num) hB)).1 hα
      simpa using this
    have hnβ : logTwo * (w.wi - w.wc - w.wd) = 0 := by
      have := (div_eq_iff (mul_ne_zero (by norm_num) hA)).1 hβ
      simpa using this
    have ha0 := (mul_eq_zero.mp hnα).resolve_left hL
    have hb0 := (mul_eq_zero.mp hnβ).resolve_left hL
    constructor <;> linarith
  · rintro ⟨ha, hb⟩ p r hp hr hm
    rcases (same_means_iff hp hr).1 hm with ⟨hc, _, _, _, hna, hnb, hnc, hnd⟩
    rw [linear_decomposition, linear_decomposition]
    have ha0 : w.wi - w.wa - w.wb = 0 := by linarith
    have hb0 : w.wi - w.wc - w.wd = 0 := by linarith
    simp only [ha0, hb0, zero_mul, add_zero, hc, hna, hnb, hnc, hnd]

theorem cross_cherry_path (p : Parameters) :
    p.la + internalLength p + p.lc = nonmatchA p + nonmatchC p - 4 * p.c / 3 := by
  dsimp [internalLength, nonmatchA, nonmatchC]
  ring

theorem cross_cherry_basis (w : Weights) (p : Parameters)
    (ha : w.wi = w.wa + w.wb) (hc : w.wi = w.wc + w.wd) :
    linearLength w p =
      (w.wa - w.wd) * (p.la + internalLength p + p.lc) +
      w.wd * (p.la + internalLength p + p.ld) +
      w.wb * (p.lb + internalLength p + p.lc) := by
  have hc' : w.wc = w.wa + w.wb - w.wd := by linarith
  dsimp [linearLength]
  rw [ha, hc']
  ring

theorem no_internal_inverse :
    ¬ ∃ f : Means → ℝ, ∀ p : Parameters, Valid p → f (means p) = internalLength p := by
  rintro ⟨f, hf⟩
  rcases positive_length_counterexample with ⟨hp, hr, hm, hlt⟩
  have he : internalLength (base 10 10) = internalLength (swapped 10 10) := by
    rw [← hf _ hp, ← hf _ hr, hm]
  exact (ne_of_lt hlt) he

end BalancedMomentsChallenge
