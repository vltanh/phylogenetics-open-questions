module
public import FastMulRFS.CounterexampleTrees

@[expose] public section

namespace FastMulRFS.Counterexample
open scoped BigOperators

/-- Elementary binomial calculation for six independent terminal survivors.
The bound is also the union bound over the fifteen species pairs. Formal part of `lem:thinning`. -/
theorem multiple_species_bound (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    multipleSpecies s ≤ 15*s^2 := by
  have hbase : 0 ≤ 1-s := sub_nonneg.mpr hs1
  have hnonneg : 0 ≤ 40*s^3*(1-s)^3 + 75*s^4*(1-s)^2 +
      54*s^5*(1-s) + 14*s^6 := by positivity
  have hid : 15*s^2-multipleSpecies s =
      40*s^3*(1-s)^3 + 75*s^4*(1-s)^2 + 54*s^5*(1-s) + 14*s^6 := by
    unfold multipleSpecies exactlyOne
    ring
  linarith

theorem multiple_species_probability (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ multipleSpecies s ∧ multipleSpecies s ≤ 1 := by
  have hb : 0 ≤ 1-s := sub_nonneg.mpr hs1
  have hid : multipleSpecies s =
      15*s^2*(1-s)^4+20*s^3*(1-s)^3+15*s^4*(1-s)^2+6*s^5*(1-s)+s^6 := by
    unfold multipleSpecies exactlyOne
    ring
  constructor
  · rw [hid]
    positivity
  · unfold multipleSpecies exactlyOne
    have h0 : 0 ≤ (1-s)^6 := by positivity
    have h1 : 0 ≤ 6*s*(1-s)^5 := by positivity
    linarith

/-- Exact PGF of the defect event: some ancestral copy retains at least
two ingroup species, or the independent outgroup survives. Formal part of `lem:thinning`. -/
theorem defect_bound (a s g : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    defectProbability a s g ≤ 15*s^2/a+g := by
  let v := multipleSpecies s
  have hv := multiple_species_probability s hs hs1
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 := hv.2
  have hD : 0 < a+(1-a)*v := by
    have hh := mul_nonneg (show 0 ≤ 1-a by linarith) hv0
    linarith
  have hden : 1-(1-a)*(1-v) = a+(1-a)*v := by ring
  have he : 1-geometricPGF a (1-v) = v/(a+(1-a)*v) := by
    unfold geometricPGF
    rw [hden]
    field_simp [hD.ne']
    ring
  have hz : 0 ≤ geometricPGF a (1-v) := by
    unfold geometricPGF
    rw [hden]
    exact div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hv1)) hD.le
  have hz1 : geometricPGF a (1-v) ≤ 1 := by
    have hh : 0 ≤ v/(a+(1-a)*v) := div_nonneg hv0 hD.le
    linarith
  have hquot : v/(a+(1-a)*v) ≤ v/a := by
    apply (div_le_div_iff₀ hD ha).mpr
    have hh := mul_nonneg (show 0 ≤ 1-a by linarith) (sq_nonneg v)
    nlinarith
  have hvhi : v/a ≤ 15*s^2/a :=
    div_le_div_of_nonneg_right (multiple_species_bound s hs hs1) ha.le
  have hgZ := mul_le_mul_of_nonneg_left hz1 hg
  have hkeep := mul_nonneg (sub_nonneg.mpr hg1) hz
  unfold defectProbability
  change 1-(1-g)*geometricPGF a (1-v) ≤ _
  nlinarith

theorem exactly_one_bounds (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/30) :
    5*s ≤ exactlyOne s ∧ exactlyOne s ≤ 6*s := by
  have hbase : 0 ≤ 1-s := by linarith
  have hlo : 1-5*s ≤ (1-s)^5 := by
    have h := one_add_mul_le_pow (a := -s) (by linarith : (-2 : ℝ) ≤ -s) 5
    simpa [sub_eq_add_neg] using h
  have hhi : (1-s)^5 ≤ 1 := pow_le_one₀ hbase (by linarith)
  unfold exactlyOne
  constructor
  · nlinarith
  · nlinarith

theorem thinning_bounds (a u : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < thinningDen a u ∧ 0 < thinningPositive a u ∧ thinningPositive a u ≤ 1 ∧
      0 ≤ thinningRatio a u ∧ thinningRatio a u < 1 := by
  have hn : 0 ≤ (1-a)*u := mul_nonneg (by linarith) hu.le
  have hD : 0 < thinningDen a u := by unfold thinningDen; linarith
  have ht : 0 < thinningPositive a u := div_pos hu hD
  refine ⟨hD,ht,?_,div_nonneg hn hD.le,?_⟩
  · apply (div_le_one hD).mpr
    have h := mul_nonneg ha.le (sub_nonneg.mpr hu1)
    unfold thinningDen
    nlinarith
  · apply (div_lt_one hD).mpr
    unfold thinningDen
    linarith

/-- The pure-birth PGF composed with independent Bernoulli retention.
This derives the thinned rational PGF before its geometric expansion. -/
theorem thinning_pgf (a u z : ℝ) :
    geometricPGF a (1-u+u*z) =
      (a*(1-u)+a*u*z)/(thinningDen a u-(1-a)*u*z) := by
  unfold geometricPGF thinningDen
  congr 1 <;> ring

/-- Formal part of `lem:thinning`. -/
theorem thinning_pgf_decomposition (a u z : ℝ)
    (hD : thinningDen a u ≠ 0) (hz : 1-thinningRatio a u*z ≠ 0) :
    geometricPGF a (1-u+u*z) = thinningZero a u +
      thinningPositive a u*(1-thinningRatio a u)*z/(1-thinningRatio a u*z) := by
  rw [thinning_pgf]
  have hden : thinningDen a u-(1-a)*u*z ≠ 0 := by
    intro h
    apply hz
    unfold thinningRatio
    field_simp [hD]
    simpa only [mul_zero] using h
  have hnorm : 1-thinningRatio a u*z =
      (thinningDen a u-(1-a)*u*z)/thinningDen a u := by
    unfold thinningRatio
    field_simp [hD]
  rw [hnorm]
  have algebra (D E : ℝ) (hD : D ≠ 0) (hE : E ≠ 0)
      (hdef : D = a+(1-a)*u) (hEdef : E = D-(1-a)*u*z) :
      (a*(1-u)+a*u*z)/E =
        a*(1-u)/D + (u/D*(1-(1-a)*u/D)*z)/(E/D) := by
    field_simp [hD,hE]
    rw [hEdef, hdef]
    ring
  unfold thinningZero thinningPositive thinningRatio
  exact algebra (thinningDen a u) (thinningDen a u-(1-a)*u*z) hD hden rfl rfl

/-- All copy counts are included. The k=5 case is P(M≥6), and k=6
is P(M≥7), for M the number of singleton-marked ancestral copies. Formal part of `lem:thinning`. -/
theorem thinning_tail (a u : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) (k : ℕ) :
    (∑' j : ℕ, thinningMass a u (j+k)) =
      thinningPositive a u*thinningRatio a u^k := by
  have hb := thinning_bounds a u ha ha1 hu hu1
  have hr0 := hb.2.2.2.1
  have hr1 := hb.2.2.2.2
  have he : ∀ j, thinningMass a u (j+k) =
      (thinningPositive a u*(1-thinningRatio a u)*thinningRatio a u^k)*
        thinningRatio a u^j := by
    intro j
    simp only [thinningMass,pow_add]
    ring
  simp_rw [he]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr0 hr1]
  field_simp [ne_of_gt (sub_pos.mpr hr1)]


/-- Formal part of `lem:thinning`. -/
theorem thinning_normalized (a u : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    thinningZero a u + ∑' j : ℕ, thinningMass a u j = 1 := by
  have h := thinning_tail a u ha ha1 hu hu1 0
  simp only [Nat.add_zero,pow_zero,mul_one] at h
  rw [h]
  have hD := (thinning_bounds a u ha ha1 hu hu1).1
  unfold thinningZero thinningPositive thinningDen at *
  field_simp [hD.ne']
  ring

theorem parameter_bounds (C : ℝ) (hC : 10000 ≤ C) :
    0 < birthParameter C ∧ birthParameter C ≤ 1/2 ∧
    0 < leafSurvival C ∧ leafSurvival C ≤ 1/30 ∧
    leafSurvival C = birthParameter C/C := by
  have hCp : 0 < C := by linarith
  have h5 : (10000 : ℝ)^5 ≤ C^5 := pow_le_pow_left₀ (by norm_num) hC 5
  have h6 : (10000 : ℝ)^6 ≤ C^6 := pow_le_pow_left₀ (by norm_num) hC 6
  have h5p : 0 < C^5 := by positivity
  have h6p : 0 < C^6 := by positivity
  refine ⟨div_pos (by norm_num) h5p,?_,div_pos (by norm_num) h6p,?_,?_⟩
  · exact (div_le_iff₀ h5p).mpr (by norm_num at h5; nlinarith)
  · exact (div_le_iff₀ h6p).mpr (by norm_num at h6; nlinarith)
  · unfold leafSurvival birthParameter
    field_simp [hCp.ne']


/-- Simple rational bounds suffice; there is no numerical threshold test. Formal part of `lem:thinning`. -/
theorem parameter_thinning_bounds (C : ℝ) (hC : 10000 ≤ C) :
    4/C ≤ thinningPositive (birthParameter C) (exactlyOne (leafSurvival C)) ∧
    thinningPositive (birthParameter C) (exactlyOne (leafSurvival C)) ≤ 6/C ∧
    2/C ≤ thinningRatio (birthParameter C) (exactlyOne (leafSurvival C)) ∧
    thinningRatio (birthParameter C) (exactlyOne (leafSurvival C)) ≤ 6/C := by
  let a := birthParameter C
  let s := leafSurvival C
  let u := exactlyOne s
  have hp := parameter_bounds C hC
  have ha : 0 < a := hp.1
  have ha1 : a ≤ 1/2 := hp.2.1
  have hs : 0 < s := hp.2.2.1
  have hs1 : s ≤ 1/30 := hp.2.2.2.1
  have hsC : s*C = a := (eq_div_iff (by linarith : C ≠ 0)).mp hp.2.2.2.2
  have hu := exactly_one_bounds s hs hs1
  have hu0 : 0 < u := by dsimp [u]; linarith [hu.1]
  have hu1 : u ≤ 1 := by dsimp [u]; linarith [hu.2]
  have hCp : 0 < C := by linarith
  have hb := thinning_bounds a u ha (by linarith) hu0 hu1
  have hD := hb.1
  have hlo : 5*a ≤ u*C := by nlinarith [mul_le_mul_of_nonneg_right hu.1 hCp.le]
  have hhi : u*C ≤ 6*a := by nlinarith [mul_le_mul_of_nonneg_right hu.2 hCp.le]
  have hfour : 4*u ≤ a := by
    have h := mul_nonneg (show 0 ≤ C-24 by linarith) hu0.le
    nlinarith
  have htlo : 4/C ≤ thinningPositive a u := by
    apply (div_le_div_iff₀ hCp hD).mpr
    unfold thinningDen
    nlinarith [mul_nonneg ha.le hu0.le]
  have hthi : thinningPositive a u ≤ 6/C := by
    apply (div_le_div_iff₀ hD hCp).mpr
    unfold thinningDen
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) hu0.le]
  have hr : thinningRatio a u = (1-a)*thinningPositive a u := by
    unfold thinningRatio thinningPositive
    ring
  have hrlo : 2/C ≤ thinningRatio a u := by
    rw [hr]
    calc
      2/C = (1/2 : ℝ)*(4/C) := by ring
      _ ≤ (1/2 : ℝ)*thinningPositive a u :=
        mul_le_mul_of_nonneg_left htlo (by norm_num)
      _ ≤ (1-a)*thinningPositive a u :=
        mul_le_mul_of_nonneg_right (by linarith) hb.2.1.le
  have hrhi : thinningRatio a u ≤ 6/C := by
    rw [hr]
    have h := mul_nonneg ha.le hb.2.1.le
    nlinarith
  exact ⟨htlo,hthi,hrlo,hrhi⟩

/-- Expected number of ancestral copies is 1/a. A union bound for copies
with two retained species, plus the outgroup event, gives this exact scale. Formal part of `lem:thinning`. -/
theorem coupling_parameter_identity (C : ℝ) (hC : 0 < C) :
    15*(leafSurvival C)^2/birthParameter C+outgroupSurvival C = 16/C^7 := by
  unfold leafSurvival birthParameter outgroupSurvival
  field_simp [hC.ne']
  ring

end FastMulRFS.Counterexample
