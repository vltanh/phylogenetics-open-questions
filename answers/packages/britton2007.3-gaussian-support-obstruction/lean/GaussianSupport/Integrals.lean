import GaussianSupport.Defs

noncomputable section
open MeasureTheory

namespace GaussianSupport

/-- Explicit polynomial antiderivative; its derivative is checked by ring normalization. -/
def primitive₀ (x : ℝ) : ℝ :=
  (9836602018824134393856 : ℝ) * x ^ 1 +
  (5464778899346741329920 : ℝ) * x ^ 2 +
  (-7083972647301331353600 : ℝ) * x ^ 3 +
  (-6746640616477458432000 : ℝ) * x ^ 4 +
  (3748133675820810240000 : ℝ) * x ^ 5 +
  (4858691801989939200000 : ℝ) * x ^ 6 +
  (-1156831381426176000000 : ℝ) * x ^ 7 +
  (-2249394352773120000000 : ℝ) * x ^ 8 +
  (138851503257600000000 : ℝ) * x ^ 9 +
  (694257516288000000000 : ℝ) * x ^ 10 +
  (385698620160000000000 / 11 : ℝ) * x ^ 11 +
  (-142851340800000000000 : ℝ) * x ^ 12 +
  (-238085568000000000000 / 13 : ℝ) * x ^ 13 +
  (18895680000000000000 : ℝ) * x ^ 14 +
  (3499200000000000000 : ℝ) * x ^ 15 +
  (-1458000000000000000 : ℝ) * x ^ 16 +
  (-5670000000000000000 / 17 : ℝ) * x ^ 17 +
  (50000000000000000 : ℝ) * x ^ 18 +
  (250000000000000000 / 19 : ℝ) * x ^ 19

theorem primitive₀_hasDerivAt (x : ℝ) :
    HasDerivAt primitive₀ (likelihood₀ x) x := by
  have h := (((((((((((((((((((HasDerivAt.const_mul (9836602018824134393856 : ℝ) (hasDerivAt_pow 1 x)).add (HasDerivAt.const_mul (5464778899346741329920 : ℝ) (hasDerivAt_pow 2 x))).add (HasDerivAt.const_mul (-7083972647301331353600 : ℝ) (hasDerivAt_pow 3 x))).add (HasDerivAt.const_mul (-6746640616477458432000 : ℝ) (hasDerivAt_pow 4 x))).add (HasDerivAt.const_mul (3748133675820810240000 : ℝ) (hasDerivAt_pow 5 x))).add (HasDerivAt.const_mul (4858691801989939200000 : ℝ) (hasDerivAt_pow 6 x))).add (HasDerivAt.const_mul (-1156831381426176000000 : ℝ) (hasDerivAt_pow 7 x))).add (HasDerivAt.const_mul (-2249394352773120000000 : ℝ) (hasDerivAt_pow 8 x))).add (HasDerivAt.const_mul (138851503257600000000 : ℝ) (hasDerivAt_pow 9 x))).add (HasDerivAt.const_mul (694257516288000000000 : ℝ) (hasDerivAt_pow 10 x))).add (HasDerivAt.const_mul (385698620160000000000 / 11 : ℝ) (hasDerivAt_pow 11 x))).add (HasDerivAt.const_mul (-142851340800000000000 : ℝ) (hasDerivAt_pow 12 x))).add (HasDerivAt.const_mul (-238085568000000000000 / 13 : ℝ) (hasDerivAt_pow 13 x))).add (HasDerivAt.const_mul (18895680000000000000 : ℝ) (hasDerivAt_pow 14 x))).add (HasDerivAt.const_mul (3499200000000000000 : ℝ) (hasDerivAt_pow 15 x))).add (HasDerivAt.const_mul (-1458000000000000000 : ℝ) (hasDerivAt_pow 16 x))).add (HasDerivAt.const_mul (-5670000000000000000 / 17 : ℝ) (hasDerivAt_pow 17 x))).add (HasDerivAt.const_mul (50000000000000000 : ℝ) (hasDerivAt_pow 18 x))).add (HasDerivAt.const_mul (250000000000000000 / 19 : ℝ) (hasDerivAt_pow 19 x)))
  convert h using 1
  · funext y
    norm_num [primitive₀, Pi.add_apply] <;> ring
  · norm_num [likelihood₀] <;> ring

theorem integral_likelihood₀ :
    (∫ x in (0 : ℝ)..1, likelihood₀ x) = mass₀ := by
  have hc : Continuous likelihood₀ := by unfold likelihood₀; fun_prop
  calc
    _ = primitive₀ 1 - primitive₀ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => primitive₀_hasDerivAt x) (hc.intervalIntegrable 0 1)
    _ = mass₀ := by norm_num [primitive₀, mass₀]

/-- Explicit polynomial antiderivative; its derivative is checked by ring normalization. -/
def primitive₁ (x : ℝ) : ℝ :=
  (383808888404050968576 : ℝ) * x ^ 1 +
  (639681480673418280960 : ℝ) * x ^ 2 +
  (434351622679481548800 : ℝ) * x ^ 3 +
  (-65810851921133568000 : ℝ) * x ^ 4 +
  (-285180358324912128000 : ℝ) * x ^ 5 +
  (-128642611779993600000 : ℝ) * x ^ 6 +
  (304679870005248000000 / 7 : ℝ) * x ^ 7 +
  (56422198149120000000 : ℝ) * x ^ 8 +
  (10448555212800000000 : ℝ) * x ^ 9 +
  (-7352687001600000000 : ℝ) * x ^ 10 +
  (-41923215360000000000 / 11 : ℝ) * x ^ 11 +
  (-199065600000000000 : ℝ) * x ^ 12 +
  (3649536000000000000 / 13 : ℝ) * x ^ 13 +
  (552960000000000000 / 7 : ℝ) * x ^ 14 +
  (20480000000000000 / 3 : ℝ) * x ^ 15

theorem primitive₁_hasDerivAt (x : ℝ) :
    HasDerivAt primitive₁ (likelihood₁ x) x := by
  have h := (((((((((((((((HasDerivAt.const_mul (383808888404050968576 : ℝ) (hasDerivAt_pow 1 x)).add (HasDerivAt.const_mul (639681480673418280960 : ℝ) (hasDerivAt_pow 2 x))).add (HasDerivAt.const_mul (434351622679481548800 : ℝ) (hasDerivAt_pow 3 x))).add (HasDerivAt.const_mul (-65810851921133568000 : ℝ) (hasDerivAt_pow 4 x))).add (HasDerivAt.const_mul (-285180358324912128000 : ℝ) (hasDerivAt_pow 5 x))).add (HasDerivAt.const_mul (-128642611779993600000 : ℝ) (hasDerivAt_pow 6 x))).add (HasDerivAt.const_mul (304679870005248000000 / 7 : ℝ) (hasDerivAt_pow 7 x))).add (HasDerivAt.const_mul (56422198149120000000 : ℝ) (hasDerivAt_pow 8 x))).add (HasDerivAt.const_mul (10448555212800000000 : ℝ) (hasDerivAt_pow 9 x))).add (HasDerivAt.const_mul (-7352687001600000000 : ℝ) (hasDerivAt_pow 10 x))).add (HasDerivAt.const_mul (-41923215360000000000 / 11 : ℝ) (hasDerivAt_pow 11 x))).add (HasDerivAt.const_mul (-199065600000000000 : ℝ) (hasDerivAt_pow 12 x))).add (HasDerivAt.const_mul (3649536000000000000 / 13 : ℝ) (hasDerivAt_pow 13 x))).add (HasDerivAt.const_mul (552960000000000000 / 7 : ℝ) (hasDerivAt_pow 14 x))).add (HasDerivAt.const_mul (20480000000000000 / 3 : ℝ) (hasDerivAt_pow 15 x)))
  convert h using 1
  · funext y
    norm_num [primitive₁, Pi.add_apply] <;> ring
  · norm_num [likelihood₁] <;> ring

theorem integral_likelihood₁ :
    (∫ x in (0 : ℝ)..1, likelihood₁ x) = mass₁ := by
  have hc : Continuous likelihood₁ := by unfold likelihood₁; fun_prop
  calc
    _ = primitive₁ 1 - primitive₁ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => primitive₁_hasDerivAt x) (hc.intervalIntegrable 0 1)
    _ = mass₁ := by norm_num [primitive₁, mass₁]

theorem evidence_exact (t : Topology) :
    evidence t = ![mass₀, mass₁, mass₁] t := by
  fin_cases t
  · exact integral_likelihood₀
  · exact integral_likelihood₁
  · exact integral_likelihood₁

end GaussianSupport
