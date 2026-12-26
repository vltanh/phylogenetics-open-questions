module
public import Mathlib

@[expose] public noncomputable section

namespace SnappBoundaryChallenge

/-- The four complement pairs are 000/111, 001/110, 010/101, 011/100.
Each value is the probability of ONE pattern in that pair. -/
abbrev Triple := Fin 4 → ℝ

def TripleNormalized (p : Triple) : Prop :=
  2 * (p 0 + p 1 + p 2 + p 3) = 1

def d12 (p : Triple) : ℝ := 2 * (p 2 + p 3)
def d13 (p : Triple) : ℝ := 2 * (p 1 + p 3)
def d23 (p : Triple) : ℝ := 2 * (p 1 + p 2)

def tripleLaw (a b c : ℝ) : Triple :=
  ![(2 - a - b - c) / 4, (b + c - a) / 4,
    (a + c - b) / 4, (a + b - c) / 4]

/-- Coalescent no-branch-mutation survival on an edge with endpoint
mismatch levels `parent` and `child`. -/
def edgeSurvival (parent child : ℝ) : ℝ := child / parent

def ratioProduct (a : ℝ) : List ℝ → ℝ
  | [] => 1
  | b :: bs => (b / a) * ratioProduct b bs

def pathEnd (a : ℝ) : List ℝ → ℝ
  | [] => a
  | b :: bs => pathEnd b bs

/-- Symmetric Beta(a,a) root shape producing mismatch h. -/
def betaShape (h : ℝ) : ℝ := h / (1 - 2 * h)

/-- Root spin variance r, squared mutation attenuation t. -/
def pairMoment (r t : ℝ) : ℝ := t * r

def fourthMoment (r t : ℝ) : ℝ := 3 * t ^ 2 * r ^ 2 / (1 + 2 * r)

/-- Probability of one specified singleton or tripleton pattern. -/
def singletonMass (r t : ℝ) : ℝ := (1 - fourthMoment r t) / 16

/-- Probability of one specified doubleton pattern. -/
def doubletonMass (r t : ℝ) : ℝ :=
  (1 - 2 * pairMoment r t + fourthMoment r t) / 16

def constantMass (r t : ℝ) : ℝ :=
  (1 + 6 * pairMoment r t + fourthMoment r t) / 16

def quartetRatio (r t : ℝ) : ℝ := doubletonMass r t / singletonMass r t

/-- The sign deciding representability after polymorphic ascertainment. -/
def obstruction (r t : ℝ) : ℝ :=
  (1 + 2 * r) * (1 - 4 * t * r) + 9 * t ^ 2 * r ^ 2

/-- Doubleton/singleton ratio of the proper mutation-free star, 0<s<1. -/
def neutralRatio (s : ℝ) : ℝ := (1 + s) / (1 + 3 * s)

def fittedVariance (R : ℝ) : ℝ := (1 - R) / (3 * R - 1)

def separatingAttenuation (r : ℝ) : ℝ := 2 * (1 + 2 * r) / (9 * r)

end SnappBoundaryChallenge

namespace SnappBoundaryChallenge

/-- Finite algebraic part of `prop:triple`. -/
theorem triple_reconstruction (p : Triple) (hp : TripleNormalized p) :
    p = tripleLaw (d12 p) (d13 p) (d23 p) := by
  unfold TripleNormalized at hp
  funext i
  fin_cases i <;> simp [tripleLaw, d12, d13, d23] <;> linarith

/-- Finite algebraic part of `prop:triple`. -/
theorem triples_equal_of_pairs (p q : Triple)
    (hp : TripleNormalized p) (hq : TripleNormalized q)
    (h12 : d12 p = d12 q) (h13 : d13 p = d13 q) (h23 : d23 p = d23 q) :
    p = q := by
  rw [triple_reconstruction p hp, triple_reconstruction q hq, h12, h13, h23]

/-- Finite algebraic part of `prop:fit`. -/
theorem mixture_mismatch_monotone (a b s : ℝ)
    (hab : a ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * a + s * b ≤ b := by
  have _ := hs0
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hab)]

/-- Finite algebraic part of `prop:fit`. -/
theorem survival_fit (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    0 < edgeSurvival a b ∧ edgeSurvival a b ≤ 1 ∧
      a * edgeSurvival a b = b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  refine ⟨div_pos hb ha, (div_le_one ha).mpr hba, ?_⟩
  unfold edgeSurvival
  field_simp [ne_of_gt ha]

/-- Finite algebraic part of `prop:fit`. -/
theorem path_fit (a : ℝ) (xs : List ℝ) (ha : a ≠ 0)
    (hxs : ∀ x ∈ xs, x ≠ 0) :
    a * ratioProduct a xs = pathEnd a xs := by
  induction xs generalizing a with
  | nil => simp [ratioProduct, pathEnd]
  | cons b bs ih =>
    have hb : b ≠ 0 := hxs b (by simp)
    have ht : ∀ x ∈ bs, x ≠ 0 := by
      intro x hx
      exact hxs x (by simp [hx])
    calc
      a * ratioProduct a (b :: bs) = b * ratioProduct b bs := by
        simp only [ratioProduct]
        field_simp [ha]
      _ = pathEnd b bs := ih b hb ht
      _ = pathEnd a (b :: bs) := rfl

/-- Finite algebraic part of `prop:fit`. -/
theorem equal_pairs_collapse_edge (a b Z : ℝ) (ha : 0 < a) (hZ : 0 < Z)
    (he : b / Z = a / Z) : b = a ∧ edgeSurvival a b = 1 := by
  have hle : b ≤ a := (div_le_div_iff_of_pos_right hZ).mp (le_of_eq he)
  have hge : a ≤ b := (div_le_div_iff_of_pos_right hZ).mp (le_of_eq he.symm)
  have hb : b = a := le_antisymm hle hge
  refine ⟨hb, ?_⟩
  simp [edgeSurvival, hb, ne_of_gt ha]

/-- Finite algebraic part of `prop:fit`. -/
theorem beta_root_fit (h : ℝ) (h0 : 0 < h) (h1 : h < 1 / 2) :
    0 < betaShape h ∧ betaShape h / (2 * betaShape h + 1) = h := by
  have hd : 0 < 1 - 2 * h := by linarith
  have hp : 0 < betaShape h := div_pos h0 hd
  refine ⟨hp, ?_⟩
  have hn : 2 * betaShape h + 1 ≠ 0 := by positivity
  have cancel : betaShape h * (1 - 2 * h) = h := div_mul_cancel₀ h (ne_of_gt hd)
  apply (div_eq_iff hn).mpr
  nlinarith [cancel]

/-- Finite algebraic part of `thm:conditional`. -/
theorem quartet_normalized (r t : ℝ) :
    2 * constantMass r t + 8 * singletonMass r t +
      6 * doubletonMass r t = 1 := by
  unfold constantMass singletonMass doubletonMass
  ring

/-- Finite algebraic part of `prop:witness`. -/
theorem neutral_quartet_inequality (r : ℝ) (hr : 0 < r) :
    2 * doubletonMass r 1 - singletonMass r 1 =
      (1 - r) ^ 2 / (16 * (1 + 2 * r)) ∧
    singletonMass r 1 ≤ 2 * doubletonMass r 1 := by
  have hd : 1 + 2 * r ≠ 0 := by positivity
  have he : 2 * doubletonMass r 1 - singletonMass r 1 =
      (1 - r) ^ 2 / (16 * (1 + 2 * r)) := by
    unfold doubletonMass singletonMass pairMoment fourthMoment
    field_simp [hd]
    ring
  refine ⟨he, ?_⟩
  have hn : 0 ≤ (1 - r) ^ 2 / (16 * (1 + 2 * r)) := by positivity
  linarith

/-- Finite algebraic part of `thm:conditional`. -/
theorem obstruction_identity (r t : ℝ) (hr : 0 < r) :
    2 * doubletonMass r t - singletonMass r t =
      obstruction r t / (16 * (1 + 2 * r)) := by
  have hd : 1 + 2 * r ≠ 0 := by positivity
  unfold doubletonMass singletonMass pairMoment fourthMoment obstruction
  field_simp [hd]
  ring

/-- Finite algebraic part of `thm:threshold`. -/
theorem obstruction_completed_square (r t : ℝ) :
    9 * obstruction r t = (9 * r * t - 2 * (1 + 2 * r)) ^ 2 +
      (1 + 2 * r) * (5 - 8 * r) := by
  unfold obstruction
  ring

/-- Finite algebraic part of `thm:threshold`. -/
theorem sharp_threshold (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ obstruction r t < 0) ↔ 5 / 8 < r := by
  constructor
  · rintro ⟨t, _, _, ht⟩
    by_contra hn
    have hle : r ≤ 5 / 8 := le_of_not_gt hn
    have hprod : 0 ≤ (1 + 2 * r) * (5 - 8 * r) := by
      apply mul_nonneg <;> linarith
    have hid := obstruction_completed_square r t
    nlinarith [sq_nonneg (9 * r * t - 2 * (1 + 2 * r))]
  · intro hr
    have hden : 0 < 9 * r := by positivity
    refine ⟨separatingAttenuation r, ?_, ?_, ?_⟩
    · unfold separatingAttenuation
      positivity
    · unfold separatingAttenuation
      apply (div_lt_one hden).mpr
      linarith
    · have he : obstruction r (separatingAttenuation r) =
          (1 + 2 * r) * (5 - 8 * r) / 9 := by
        unfold obstruction separatingAttenuation
        field_simp [ne_of_gt hr0]
        ring
      rw [he]
      have hp : 0 < 1 + 2 * r := by linarith
      have hn : 5 - 8 * r < 0 := by linarith
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hn) (by norm_num)

/-- Finite algebraic part of `thm:conditional`. -/
theorem neutral_ratio_range (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    1 / 2 < neutralRatio s ∧ neutralRatio s < 1 := by
  have hd : 0 < 1 + 3 * s := by positivity
  unfold neutralRatio
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith
  · apply (div_lt_one hd).mpr
    linarith

/-- Finite algebraic part of `thm:conditional`. -/
theorem neutral_ratio_inverse (R : ℝ) (h0 : 1 / 2 < R) (h1 : R < 1) :
    0 < fittedVariance R ∧ fittedVariance R < 1 ∧
      neutralRatio (fittedVariance R) = R := by
  have hd : 0 < 3 * R - 1 := by linarith
  have hn : 0 < 1 - R := by linarith
  have hs : 0 < fittedVariance R := div_pos hn hd
  refine ⟨hs, ?_, ?_⟩
  · unfold fittedVariance
    apply (div_lt_one hd).mpr
    linarith
  · have hd2 : 1 + 3 * fittedVariance R ≠ 0 := by positivity
    have cancel : fittedVariance R * (3 * R - 1) = 1 - R := div_mul_cancel₀ (1 - R) (ne_of_gt hd)
    unfold neutralRatio
    apply (div_eq_iff hd2).mpr
    nlinarith [cancel]

/-- Finite algebraic part of `thm:conditional`. -/
theorem neutral_ratio_unique (s R : ℝ) (hs : 0 < s)
    (hR : 1 / 2 < R) (h : neutralRatio s = R) :
    s = fittedVariance R := by
  have hd : 1 + 3 * s ≠ 0 := by positivity
  have hdR : 3 * R - 1 ≠ 0 := by linarith
  have he : 1 + s = R * (1 + 3 * s) := by
    exact (div_eq_iff hd).mp h
  unfold fittedVariance
  apply (eq_div_iff hdR).mpr
  nlinarith

/-- Finite algebraic part of `thm:conditional`. -/
theorem neutral_ratio_boundary_gap (s : ℝ) (hs : 0 < s) :
    neutralRatio s - 1 / 2 = (1 - s) / (2 * (1 + 3 * s)) := by
  have hd : 1 + 3 * s ≠ 0 := by positivity
  unfold neutralRatio
  field_simp [hd]
  ring

/-- Finite algebraic part of `thm:conditional`. -/
theorem neutral_ratio_approaches_boundary (eps : ℝ) (heps : 0 < eps) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      0 < neutralRatio s - 1 / 2 ∧ neutralRatio s - 1 / 2 < eps := by
  let s := 1 / (1 + eps)
  have hd : 0 < 1 + eps := by positivity
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    dsimp [s]
    apply (div_lt_one hd).mpr
    linarith
  have hr := (neutral_ratio_range s hs0 hs1).1
  refine ⟨s, hs0, hs1, by linarith, ?_⟩
  have hid : neutralRatio s - 1 / 2 = eps / (2 * (eps + 4)) := by
    dsimp [s, neutralRatio]
    field_simp [ne_of_gt hd]
    ring
  rw [hid]
  have hden : 0 < 2 * (eps + 4) := by positivity
  apply (div_lt_iff₀ hden).mpr
  nlinarith [sq_nonneg eps]

/-- Finite algebraic part of `thm:conditional`. -/
theorem neutral_ratio_separated_below (s R : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (hR : R < 1 / 2) :
    0 < 1 / 2 - R ∧ 1 / 2 - R < neutralRatio s - R := by
  have h := (neutral_ratio_range s hs0 hs1).1
  constructor <;> linarith

/-- Finite algebraic part of `thm:four`. -/
theorem fourth_moment_gap (r t : ℝ) (hr0 : 0 < r) (ht0 : 0 < t)
    (ht1 : t < 1) :
    fourthMoment (pairMoment r t) 1 - fourthMoment r t =
      6 * t ^ 2 * r ^ 3 * (1 - t) /
        ((1 + 2 * t * r) * (1 + 2 * r)) ∧
    fourthMoment r t < fourthMoment (pairMoment r t) 1 := by
  have hd1 : 1 + 2 * t * r ≠ 0 := by positivity
  have hd2 : 1 + 2 * r ≠ 0 := by positivity
  have he : fourthMoment (pairMoment r t) 1 - fourthMoment r t =
      6 * t ^ 2 * r ^ 3 * (1 - t) /
        ((1 + 2 * t * r) * (1 + 2 * r)) := by
    unfold fourthMoment pairMoment
    field_simp [hd1, hd2]
    ring
  refine ⟨he, ?_⟩
  have hdiff : 0 < 1 - t := sub_pos.mpr ht1
  have hn : 0 < 6 * t ^ 2 * r ^ 3 * (1 - t) /
        ((1 + 2 * t * r) * (1 + 2 * r)) := by positivity
  linarith

/-- Finite algebraic part of `thm:conditional`. -/
theorem star_mass_bounds (r t : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 < doubletonMass r t ∧ doubletonMass r t < singletonMass r t := by
  let q := pairMoment r t
  let u := fourthMoment r t
  have hd : 0 < 1 + 2 * r := by positivity
  have hq0 : 0 < q := mul_pos ht0 hr0
  have hqr : q < r := by
    dsimp [q, pairMoment]
    simpa using mul_lt_mul_of_pos_right ht1 hr0
  have hq1 : q < 1 := lt_trans hqr hr1
  have hu : u * (1 + 2 * r) = 3 * q ^ 2 := by
    dsimp [u, q, fourthMoment, pairMoment]
    field_simp [ne_of_gt hd]
  have huq : u < q := by
    have hpos : 0 < q * (1 + 2 * r - 3 * q) := by
      apply mul_pos hq0
      linarith
    have hh : u * (1 + 2 * r) < q * (1 + 2 * r) := by nlinarith
    exact (mul_lt_mul_iff_left₀ hd).mp hh
  have hp : 0 < (1 - r) * (1 + r) := by
    apply mul_pos <;> linarith
  have hprod : 0 ≤ (r - q) * (2 + r - 3 * q) := by
    apply mul_nonneg <;> linarith
  have hnum : 0 < 1 - 2 * q + u := by
    have hh : (0 : ℝ) * (1 + 2 * r) <
        (1 - 2 * q + u) * (1 + 2 * r) := by nlinarith
    exact (mul_lt_mul_iff_left₀ hd).mp hh
  change 0 < (1 - 2 * q + u) / 16 ∧
    (1 - 2 * q + u) / 16 < (1 - u) / 16
  constructor
  · positivity
  · linarith

/-- Finite algebraic part of `thm:conditional`. -/
theorem ascertained_fit_iff (r t : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ neutralRatio s = quartetRatio r t) ↔
      0 < obstruction r t := by
  obtain ⟨hp2, hp21⟩ := star_mass_bounds r t hr0 hr1 ht0 ht1
  have hp1 : 0 < singletonMass r t := lt_trans hp2 hp21
  have hR1 : quartetRatio r t < 1 := (div_lt_one hp1).mpr hp21
  have hd : 0 < 16 * (1 + 2 * r) := by positivity
  have hid := obstruction_identity r t hr0
  have hmul : (2 * doubletonMass r t - singletonMass r t) *
      (16 * (1 + 2 * r)) = obstruction r t :=
    (eq_div_iff (ne_of_gt hd)).mp hid
  have hiff : 1 / 2 < quartetRatio r t ↔ 0 < obstruction r t := by
    unfold quartetRatio
    rw [lt_div_iff₀ hp1]
    constructor
    · intro h
      have hp : 0 < 2 * doubletonMass r t - singletonMass r t := by linarith
      have hh := mul_pos hp hd
      linarith
    · intro h
      have hh : 0 < 2 * doubletonMass r t - singletonMass r t := by
        have he : (0 : ℝ) * (16 * (1 + 2 * r)) <
            (2 * doubletonMass r t - singletonMass r t) *
              (16 * (1 + 2 * r)) := by linarith
        exact (mul_lt_mul_iff_left₀ hd).mp he
      linarith
  constructor
  · rintro ⟨s, hs0, hs1, he⟩
    have hs := (neutral_ratio_range s hs0 hs1).1
    rw [he] at hs
    exact hiff.mp hs
  · intro h
    have hR0 := hiff.mpr h
    obtain ⟨hs0, hs1, he⟩ := neutral_ratio_inverse (quartetRatio r t) hR0 hR1
    exact ⟨fittedVariance (quartetRatio r t), hs0, hs1, he⟩

/-- Finite algebraic part of `prop:witness`. -/
theorem rational_witness :
    singletonMass (3 / 4) (3 / 4) = 397 / 10240 ∧
    doubletonMass (3 / 4) (3 / 4) = 163 / 10240 ∧
    singletonMass (3 / 4) (3 / 4) -
      2 * doubletonMass (3 / 4) (3 / 4) = 71 / 10240 := by
  norm_num [singletonMass, doubletonMass, fourthMoment, pairMoment]

/-- Finite algebraic part of `prop:witness`. -/
theorem ascertainment_preserves_sign (p1 p2 Z : ℝ) (hZ : 0 < Z) :
    (p1 / Z ≤ 2 * (p2 / Z)) ↔ p1 ≤ 2 * p2 := by
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hZ]

end SnappBoundaryChallenge
