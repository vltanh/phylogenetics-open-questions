module

public import CalibratedDates.NetworkDefs
public import CalibratedDates.Gall

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory Real

variable {p : Gall} {x y : Network} {K : Set Network}

theorem moment_formula (hp : Allowed p) (j : Pair) (s : ℕ) :
    (1+s*p.compression)*moment p j s = signal p j s := by
  have ht := hp.young.le
  have hb := hp.factor
  have hr := ((hp.young.trans hp.leftAge).trans hp.leftRoot).le
  cases j with
  | parents => exact meet_transform hb hr s
  | first => exact sister_transform hb hr (hp.young.trans hp.leftAge).le s
  | second => exact sister_transform hb hr (hp.young.trans hp.rightAge).le s
  | both =>
    simp only [moment,pairLaw,twin,signal]
    linear_combination before_transform hb ht s +
      exp (-p.join)*(1-splitChance p.share)*meet_transform hb ht s +
      exp (-p.join)*splitChance p.share*meet_transform hb hr s

private theorem bounded_stamp {β t : ℝ} (hb : 0 < β) (ht : 0 ≤ t) (s : ℕ) :
    stamp β t ^ s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (exp_pos _).le _, pow_le_one₀ (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht))⟩

private theorem bounded_affine {β r t g : ℝ} (hb : 0 < β) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hg : 0 < g) (h1 : g < 1) (s : ℕ) :
    affineMoment β r t g s ∈ Set.Icc 0 1 := by
  have hu := bounded_stamp hb hr s
  have hv := bounded_stamp hb ht s
  have hh := sub_pos.mpr h1
  unfold affineMoment
  refine ⟨add_nonneg (mul_nonneg hg.le hv.1) (mul_nonneg hh.le hu.1), ?_⟩
  linarith [mul_le_of_le_one_right hg.le hv.2, mul_le_of_le_one_right hh.le hu.2]

private theorem bounded_signal (hp : Allowed p) (j : Pair) (s : ℕ) :
    signal p j s ∈ Set.Icc 0 1 := by
  have ht := hp.young.le
  have hb := hp.factor
  have hr := (hp.young.trans hp.leftAge).trans hp.leftRoot
  cases j with
  | parents => exact bounded_stamp hb hr.le s
  | first => exact bounded_affine hb hr.le (hp.young.trans hp.leftAge).le hp.split hp.interior s
  | second =>
    exact bounded_affine hb hr.le (hp.young.trans hp.rightAge).le
      (sub_pos.mpr hp.interior) (sub_lt_self 1 hp.split) s
  | both =>
    have h₁ := bounded_stamp hb ht s
    have h₂ := bounded_stamp hb hr.le s
    have h₃ : stamp p.compression p.root^s ≤ stamp p.compression p.join^s :=
      pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hp.leftAge.trans hp.leftRoot).le (by linarith))) _
    have hc : splitChance p.share ∈ Set.Icc (0:ℝ) 1 := by
      unfold splitChance
      refine ⟨mul_nonneg (by linarith [hp.split]) (by linarith [hp.interior]), ?_⟩
      nlinarith [sq_nonneg (p.share-1/2)]
    have hd := mul_nonneg hc.1 (exp_pos (-p.join)).le
    have he := (mul_le_of_le_one_right hc.1 (exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hc.2
    have hf : stamp p.compression p.join^s - stamp p.compression p.root^s ≤ 1 :=
      (sub_le_self _ h₂.1).trans h₁.2
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hd hf).trans he),
      sub_le_self _ (mul_nonneg hd (sub_nonneg.mpr h₃))⟩

private theorem bounded_moment (hp : Allowed p) (j : Pair) (s : ℕ) :
    moment p j s ∈ Set.Icc 0 1 := by
  have he := moment_formula hp j s
  have hs := bounded_signal hp j s
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hp.factor.le
  have hb : 0 < 1+s*p.compression := by linarith
  rw [← he] at hs
  exact ⟨nonneg_of_mul_nonneg_right hs.1 hb, le_of_mul_le_mul_left
    (hs.2.trans (by linarith)) hb⟩

theorem signature_range (h : legal x) : InRange (signature x) := by
  rintro (_ | ⟨i,b⟩)
  · simp [signature]
  · simp only [signature, marginal]
    split
    · split
      · exact bounded_moment h _ _
      · have hh := meet_transform h.factor (le_refl 0) (order b)
        simp only [stamp,mul_zero,exp_zero,one_pow] at hh
        have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) (order b)) h.factor.le
        have hb : 0 < 1+order b*(decode x.2).compression := by linarith
        exact ⟨nonneg_of_mul_nonneg_right (hh.symm ▸ zero_le_one) hb,
          le_of_mul_le_mul_left (hh.le.trans (by linarith)) hb⟩
    · exact bounded_moment h _ _

end CalibratedDates
