module
public import IndelMoments.Defs
public import IndelMoments.TreeLaw

@[expose] public section

namespace IndelMoments.Tree

noncomputable section

theorem length_append (x y : List Bool) :
    lengthStat (x ++ y) = lengthStat x + lengthStat y := by
  simp [lengthStat]

theorem sign_append (x y : List Bool) :
    signStat (x ++ y) = signStat x + signStat y := by
  simp [signStat]

theorem pair_append (x y : List Bool) :
    pairStat (x ++ y) = pairStat x + pairStat y + signStat x * signStat y := by
  unfold pairStat
  rw [length_append, sign_append]
  ring

theorem mixed_append (x y : List Bool) :
    mixedStat (x ++ y) = mixedStat x + mixedStat y +
      lengthStat x * signStat y + signStat x * lengthStat y := by
  unfold mixedStat
  rw [length_append, sign_append]
  ring

theorem pair_cons (x : Bool) (xs : List Bool) :
    pairStat (x :: xs) = pairStat xs + IndelMoments.sign x * signStat xs := by
  cases x <;> simp [pairStat, signStat, lengthStat, IndelMoments.sign] <;> ring

theorem site_mass (θ : Parameters) (x : Bool) :
    mean (siteLaw θ x) (fun _ => 1) = 1 := by
  simp [siteLaw, mean_bind, mean_mapped, mean_bernoulli] <;> ring

theorem site_mean_length (θ : Parameters) (x : Bool) :
    mean (siteLaw θ x) lengthStat = growth θ := by
  cases x <;>
    simp [siteLaw, mean_bind, mean_mapped, mean_bernoulli, lengthStat, growth] <;> ring

theorem site_mean_sign (θ : Parameters) (x : Bool) :
    mean (siteLaw θ x) signStat = attenuation θ * IndelMoments.sign x := by
  cases x <;>
    simp [siteLaw, mean_bind, mean_mapped, mean_bernoulli,
      signStat, attenuation, IndelMoments.sign] <;> ring

theorem site_mean_pair (θ : Parameters) (x : Bool) :
    mean (siteLaw θ x) pairStat = 0 := by
  cases x <;>
    simp [siteLaw, mean_bind, mean_mapped, mean_bernoulli,
      pairStat, signStat, lengthStat, IndelMoments.sign] <;> ring
  all_goals exact Or.inr (Or.inr True.intro)

theorem site_mean_mixed (θ : Parameters) (x : Bool) :
    mean (siteLaw θ x) mixedStat =
      attenuation θ * (1 + θ.insertion) * IndelMoments.sign x := by
  cases x <;>
    simp [siteLaw, mean_bind, mean_mapped, mean_bernoulli,
      mixedStat, signStat, lengthStat, attenuation, IndelMoments.sign] <;> ring

theorem site_mean_length_sq (θ : Parameters) (x : Bool) :
    mean (siteLaw θ x) (fun y => lengthStat y ^ 2) =
      growth θ ^ 2 + offspringVariance θ := by
  cases x <;>
    simp [siteLaw, mean_bind, mean_mapped, mean_bernoulli,
      lengthStat, growth, offspringVariance] <;> ring

theorem channel_mass (θ : Parameters) (x : List Bool) :
    mean (channel θ x) (fun _ => 1) = 1 := by
  induction x with
  | nil => exact mean_point _ _
  | cons x xs ih =>
      simp only [channel, mean_bind, mean_mapped, ih]
      exact site_mass θ x

/-- The first-moment regressions are obtained from the literal sequence channel. Formal part of `lem:tree-channel`. -/
theorem channel_mean_length (θ : Parameters) (x : List Bool) :
    mean (channel θ x) lengthStat = growth θ * lengthStat x := by
  induction x with
  | nil => simp [channel, mean_point, lengthStat]
  | cons x xs ih =>
      simp only [channel, mean_bind, mean_mapped, length_append, mean_add,
        mean_const _ (channel_mass θ xs), ih,
        mean_const _ (site_mass θ x), site_mean_length]
      simp [lengthStat] <;> ring

/-- Formal part of `lem:tree-channel`. -/
theorem channel_mean_sign (θ : Parameters) (x : List Bool) :
    mean (channel θ x) signStat = attenuation θ * signStat x := by
  induction x with
  | nil => simp [channel, mean_point, signStat]
  | cons x xs ih =>
      simp only [channel, mean_bind, mean_mapped, sign_append, mean_add,
        mean_const _ (channel_mass θ xs), ih,
        mean_const _ (site_mass θ x), site_mean_sign]
      simp [signStat] <;> ring

/-- The nonlocal pair contrast is a polynomial in observed one-mer counts and
length. It has a closed regression even though adjacent two-mer contrasts do not. Formal part of `lem:tree-channel`. -/
theorem channel_mean_pair (θ : Parameters) (x : List Bool) :
    mean (channel θ x) pairStat = attenuation θ ^ 2 * pairStat x := by
  induction x with
  | nil => simp [channel, mean_point, pairStat, signStat, lengthStat]
  | cons x xs ih =>
      simp only [channel, mean_bind, mean_mapped, pair_append, mean_add,
        mean_const _ (channel_mass θ xs), mean_const_mul,
        mean_mul_const, ih, channel_mean_sign,
        mean_const _ (site_mass θ x), site_mean_pair, site_mean_sign]
      rw [pair_cons]
      ring

/-- This mixed moment separates survival from insertion after arbitrary path
composition. No conditional moment formula is postulated. Formal part of `lem:tree-channel`. -/
theorem channel_mean_mixed (θ : Parameters) (x : List Bool) :
    mean (channel θ x) mixedStat = attenuation θ *
      (growth θ * mixedStat x + (1 - θ.survival) * signStat x) := by
  induction x with
  | nil => simp [channel, mean_point, mixedStat, signStat, lengthStat]
  | cons x xs ih =>
      simp only [channel, mean_bind, mean_mapped, mixed_append, mean_add,
        mean_const _ (channel_mass θ xs), mean_const_mul, mean_mul_const,
        ih, channel_mean_sign, channel_mean_length,
        mean_const _ (site_mass θ x), site_mean_mixed,
        site_mean_length, site_mean_sign]
      simp [mixedStat, lengthStat, signStat, growth] <;> ring

/-- Formal part of `lem:tree-channel`. -/
theorem channel_mean_length_sq (θ : Parameters) (x : List Bool) :
    mean (channel θ x) (fun y => lengthStat y ^ 2) =
      growth θ ^ 2 * lengthStat x ^ 2 + offspringVariance θ * lengthStat x := by
  induction x with
  | nil => simp [channel, mean_point, lengthStat]
  | cons x xs ih =>
      have he (a b : List Bool) : lengthStat (a ++ b) ^ 2 =
          lengthStat a ^ 2 + lengthStat b ^ 2 + 2 * lengthStat a * lengthStat b := by
        rw [length_append]
        ring
      simp only [channel, mean_bind, mean_mapped, he, mean_add,
        mean_const _ (channel_mass θ xs), mean_const_mul, mean_mul_const,
        ih, channel_mean_length, mean_const _ (site_mass θ x),
        site_mean_length_sq, site_mean_length]
      simp [lengthStat] <;> ring

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

theorem pathGrowth_append (first second : List Parameters) :
    pathGrowth (first ++ second) = pathGrowth first * pathGrowth second := by
  induction first with
  | nil => simp [pathGrowth]
  | cons θ rest ih => simp only [List.cons_append, pathGrowth, ih]; ring

theorem pathAttenuation_append (first second : List Parameters) :
    pathAttenuation (first ++ second) =
      pathAttenuation first * pathAttenuation second := by
  induction first with
  | nil => simp [pathAttenuation]
  | cons θ rest ih => simp only [List.cons_append, pathAttenuation, ih]; ring

theorem pathIntercept_append (first second : List Parameters) :
    pathIntercept (first ++ second) =
      pathGrowth second * pathIntercept first + pathIntercept second := by
  induction first with
  | nil => simp [pathIntercept]
  | cons θ rest ih =>
      simp only [List.cons_append, pathIntercept, pathGrowth_append, ih]
      ring

theorem along_mass (path : List Parameters) (x : List Bool) :
    mean (along path x) (fun _ => 1) = 1 := by
  induction path generalizing x with
  | nil => exact mean_point _ _
  | cons θ rest ih =>
      simp only [along, mean_bind, ih]
      exact channel_mass θ x

theorem along_mean_length (path : List Parameters) (x : List Bool) :
    mean (along path x) lengthStat = pathGrowth path * lengthStat x := by
  induction path generalizing x with
  | nil => simp [along, mean_point, pathGrowth]
  | cons θ rest ih =>
      simp only [along, mean_bind, ih, mean_const_mul, channel_mean_length, pathGrowth]
      ring

theorem along_mean_sign (path : List Parameters) (x : List Bool) :
    mean (along path x) signStat = pathAttenuation path * signStat x := by
  induction path generalizing x with
  | nil => simp [along, mean_point, pathAttenuation]
  | cons θ rest ih =>
      simp only [along, mean_bind, ih, mean_const_mul, channel_mean_sign, pathAttenuation]
      ring

theorem along_mean_pair (path : List Parameters) (x : List Bool) :
    mean (along path x) pairStat = pathAttenuation path ^ 2 * pairStat x := by
  induction path generalizing x with
  | nil => simp [along, mean_point, pathAttenuation]
  | cons θ rest ih =>
      simp only [along, mean_bind, ih, mean_const_mul, channel_mean_pair, pathAttenuation]
      ring

theorem along_mean_mixed (path : List Parameters) (x : List Bool) :
    mean (along path x) mixedStat = pathAttenuation path *
      (pathGrowth path * mixedStat x + pathIntercept path * signStat x) := by
  induction path generalizing x with
  | nil => simp [along, mean_point, pathAttenuation, pathGrowth, pathIntercept]
  | cons θ rest ih =>
      simp only [along, mean_bind, ih, mean_const_mul, mean_add,
        channel_mean_mixed, channel_mean_sign, pathAttenuation,
        pathGrowth, pathIntercept]
      ring

end

end IndelMoments.Tree
