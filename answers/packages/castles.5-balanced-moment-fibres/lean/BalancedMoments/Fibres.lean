module
public import BalancedMoments.Defs

namespace BalancedMoments
@[expose] public noncomputable section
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

end
end BalancedMoments
