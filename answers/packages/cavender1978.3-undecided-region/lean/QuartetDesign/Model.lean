import QuartetDesign.Defs

set_option autoImplicit false

namespace QuartetDesign

theorem mix_range {t x y : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ mix t x y ∧ mix t x y ≤ 1 := by
  unfold mix
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hy.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hy.2)]

theorem mix_close {t a b c d L : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hac : |a-c| ≤ L) (hbd : |b-d| ≤ L) :
    |mix t a b - mix t c d| ≤ L := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    |mix t a b - mix t c d| = |(1-t)*(a-c)+t*(b-d)| := by congr 1; unfold mix; ring
    _ ≤ |(1-t)*(a-c)| + |t*(b-d)| := abs_add_le _ _
    _ = (1-t)*|a-c| + t*|b-d| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg ht.1]
    _ ≤ (1-t)*L + t*L := add_le_add
      (mul_le_mul_of_nonneg_left hac ht') (mul_le_mul_of_nonneg_left hbd ht.1)
    _ = L := by ring

theorem mix_parameter {t u a b L : ℝ} (h : |b-a| ≤ L) :
    |mix t a b - mix u a b| ≤ |t-u| * L := by
  calc
    |mix t a b - mix u a b| = |(t-u)*(b-a)| := by congr 1; unfold mix; ring
    _ = |t-u| * |b-a| := abs_mul _ _
    _ ≤ |t-u| * L := mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem mix_step {t u a b c d D L : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hac : |a-c| ≤ D) (hbd : |b-d| ≤ D) (hcd : |d-c| ≤ L) :
    |mix t a b - mix u c d| ≤ D + |t-u| * L := by
  exact (abs_sub_le (mix t a b) (mix t c d) (mix u c d)).trans
    (add_le_add (mix_close ht hac hbd) (mix_parameter hcd))

theorem interp5_range (a b c d e : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (f : Bool → Bool → Bool → Bool → Bool → ℝ)
    (hf : ∀ i j k l r, 0 ≤ f i j k l r ∧ f i j k l r ≤ 1) :
    0 ≤ interp5 a b c d e f ∧ interp5 a b c d e f ≤ 1 := by
  unfold interp5 interp4 interp3 interp2 interp1
  apply mix_range ha <;> apply mix_range hb <;> apply mix_range hc <;>
    apply mix_range hd <;> apply mix_range he <;> apply hf

theorem interp5_close (a b c d e : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (f g : Bool → Bool → Bool → Bool → Bool → ℝ) (L : ℝ)
    (hf : ∀ i j k l r, |f i j k l r-g i j k l r| ≤ L) :
    |interp5 a b c d e f-interp5 a b c d e g| ≤ L := by
  unfold interp5 interp4 interp3 interp2 interp1
  apply mix_close ha <;> apply mix_close hb <;> apply mix_close hc <;>
    apply mix_close hd <;> apply mix_close he <;> apply hf

theorem raw_formula (p : Params) (f : Outcome → ℝ) : raw p f = expected p f := by
  simp [raw, interp5, interp4, interp3, interp2, interp1, mix, observe,
    expected, prob0, prob1, prob2, prob3, fidelity]
  ring

theorem corner_interpolation (p : Params) (f : Outcome → ℝ) :
    expected p f = interp5 (2*p 0) (2*p 1) (2*p 2) (2*p 3) (2*p 4)
      (cornerValue f) := by
  simp [cornerValue, corner, interp5, interp4, interp3, interp2, interp1,
    mix, expected, prob0, prob1, prob2, prob3, fidelity]
  ring

theorem expected_range (p : Params) (hp : Valid p) (f : Outcome → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ expected p f ∧ expected p f ≤ 1 := by
  rw [← raw_formula]
  apply interp5_range
  all_goals first
    | exact ⟨(hp _).1, le_trans (hp _).2 (by norm_num)⟩
    | intro i j k l r; exact hf _

theorem expected_close (p : Params) (hp : Valid p) (f g : Outcome → ℝ) (L : ℝ)
    (hfg : ∀ i, |f i-g i| ≤ L) :
    |expected p f-expected p g| ≤ L := by
  rw [← raw_formula, ← raw_formula]
  apply interp5_close
  all_goals first
    | exact ⟨(hp _).1, le_trans (hp _).2 (by norm_num)⟩
    | intro i j k l r; exact hfg _

theorem expected_scale (p : Params) (f : Outcome → ℝ) (t : ℝ) :
    expected p (fun i => t*f i) = t*expected p f := by
  unfold expected
  ring

theorem expected_const (p : Params) (t : ℝ) : expected p (fun _ => t) = t := by
  unfold expected prob0
  ring


theorem interp1_close (a1 : ℝ) (f g : Bool → ℝ) (L : ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (hf : ∀ x1, |f x1-g x1| ≤ L) :
    |interp1 a1 f-interp1 a1 g| ≤ L := by
  unfold interp1
  apply mix_close ha1 <;> apply hf

theorem interp2_close (a1 a2 : ℝ) (f g : Bool → Bool → ℝ) (L : ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1)
    (hf : ∀ x1 x2, |f x1 x2-g x1 x2| ≤ L) :
    |interp2 a1 a2 f-interp2 a1 a2 g| ≤ L := by
  unfold interp2 interp1
  apply mix_close ha1 <;> apply mix_close ha2 <;> apply hf

theorem interp3_close (a1 a2 a3 : ℝ) (f g : Bool → Bool → Bool → ℝ) (L : ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1)
    (ha3 : 0 ≤ a3 ∧ a3 ≤ 1)
    (hf : ∀ x1 x2 x3, |f x1 x2 x3-g x1 x2 x3| ≤ L) :
    |interp3 a1 a2 a3 f-interp3 a1 a2 a3 g| ≤ L := by
  unfold interp3 interp2 interp1
  apply mix_close ha1 <;> apply mix_close ha2 <;> apply mix_close ha3 <;> apply hf

theorem interp4_close (a1 a2 a3 a4 : ℝ) (f g : Bool → Bool → Bool → Bool → ℝ) (L : ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1)
    (ha3 : 0 ≤ a3 ∧ a3 ≤ 1)
    (ha4 : 0 ≤ a4 ∧ a4 ≤ 1)
    (hf : ∀ x1 x2 x3 x4, |f x1 x2 x3 x4-g x1 x2 x3 x4| ≤ L) :
    |interp4 a1 a2 a3 a4 f-interp4 a1 a2 a3 a4 g| ≤ L := by
  unfold interp4 interp3 interp2 interp1
  apply mix_close ha1 <;> apply mix_close ha2 <;> apply mix_close ha3 <;> apply mix_close ha4 <;> apply hf

theorem interp1_lipschitz (a1 b1 L1 : ℝ) (f : Bool → ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hf1 : |f true-f false| ≤ L1)
    : |interp1 a1 f-interp1 b1 f| ≤ |a1-b1| * L1 := by
  exact mix_parameter hf1

theorem interp2_lipschitz (a1 a2 b1 b2 L1 L2 : ℝ) (f : Bool → Bool → ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hb2 : 0 ≤ b2 ∧ b2 ≤ 1)
    (hf1 : ∀ x2, |f true x2-f false x2| ≤ L1)
    (hf2 : ∀ x1, |f x1 true-f x1 false| ≤ L2)
    : |interp2 a1 a2 f-interp2 b1 b2 f| ≤ |a1-b1| * L1 + |a2-b2| * L2 := by
  have hfalse : |interp1 a2 (f false)-interp1 b2 (f false)| ≤ |a2-b2| * L2 := by
    apply interp1_lipschitz
    · exact ha2
    · exact hb2
    · exact hf2 false
  have htrue : |interp1 a2 (f true)-interp1 b2 (f true)| ≤ |a2-b2| * L2 := by
    apply interp1_lipschitz
    · exact ha2
    · exact hb2
    · exact hf2 true
  have hc : |interp1 b2 (f true)-interp1 b2 (f false)| ≤ L1 := by
    apply interp1_close
    · exact hb2
    · exact hf1
  have h := mix_step (u := b1) ha1 hfalse htrue hc
  simpa only [interp2, add_comm, add_left_comm, add_assoc] using h

theorem interp3_lipschitz (a1 a2 a3 b1 b2 b3 L1 L2 L3 : ℝ) (f : Bool → Bool → Bool → ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1)
    (ha3 : 0 ≤ a3 ∧ a3 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hb2 : 0 ≤ b2 ∧ b2 ≤ 1)
    (hb3 : 0 ≤ b3 ∧ b3 ≤ 1)
    (hf1 : ∀ x2 x3, |f true x2 x3-f false x2 x3| ≤ L1)
    (hf2 : ∀ x1 x3, |f x1 true x3-f x1 false x3| ≤ L2)
    (hf3 : ∀ x1 x2, |f x1 x2 true-f x1 x2 false| ≤ L3)
    : |interp3 a1 a2 a3 f-interp3 b1 b2 b3 f| ≤ |a1-b1| * L1 + |a2-b2| * L2 + |a3-b3| * L3 := by
  have hfalse : |interp2 a2 a3 (f false)-interp2 b2 b3 (f false)| ≤ |a2-b2| * L2 + |a3-b3| * L3 := by
    apply interp2_lipschitz
    · exact ha2
    · exact ha3
    · exact hb2
    · exact hb3
    · exact hf2 false
    · exact hf3 false
  have htrue : |interp2 a2 a3 (f true)-interp2 b2 b3 (f true)| ≤ |a2-b2| * L2 + |a3-b3| * L3 := by
    apply interp2_lipschitz
    · exact ha2
    · exact ha3
    · exact hb2
    · exact hb3
    · exact hf2 true
    · exact hf3 true
  have hc : |interp2 b2 b3 (f true)-interp2 b2 b3 (f false)| ≤ L1 := by
    apply interp2_close
    · exact hb2
    · exact hb3
    · exact hf1
  have h := mix_step (u := b1) ha1 hfalse htrue hc
  simpa only [interp3, add_comm, add_left_comm, add_assoc] using h

theorem interp4_lipschitz (a1 a2 a3 a4 b1 b2 b3 b4 L1 L2 L3 L4 : ℝ) (f : Bool → Bool → Bool → Bool → ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1)
    (ha3 : 0 ≤ a3 ∧ a3 ≤ 1)
    (ha4 : 0 ≤ a4 ∧ a4 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hb2 : 0 ≤ b2 ∧ b2 ≤ 1)
    (hb3 : 0 ≤ b3 ∧ b3 ≤ 1)
    (hb4 : 0 ≤ b4 ∧ b4 ≤ 1)
    (hf1 : ∀ x2 x3 x4, |f true x2 x3 x4-f false x2 x3 x4| ≤ L1)
    (hf2 : ∀ x1 x3 x4, |f x1 true x3 x4-f x1 false x3 x4| ≤ L2)
    (hf3 : ∀ x1 x2 x4, |f x1 x2 true x4-f x1 x2 false x4| ≤ L3)
    (hf4 : ∀ x1 x2 x3, |f x1 x2 x3 true-f x1 x2 x3 false| ≤ L4)
    : |interp4 a1 a2 a3 a4 f-interp4 b1 b2 b3 b4 f| ≤ |a1-b1| * L1 + |a2-b2| * L2 + |a3-b3| * L3 + |a4-b4| * L4 := by
  have hfalse : |interp3 a2 a3 a4 (f false)-interp3 b2 b3 b4 (f false)| ≤ |a2-b2| * L2 + |a3-b3| * L3 + |a4-b4| * L4 := by
    apply interp3_lipschitz
    · exact ha2
    · exact ha3
    · exact ha4
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hf2 false
    · exact hf3 false
    · exact hf4 false
  have htrue : |interp3 a2 a3 a4 (f true)-interp3 b2 b3 b4 (f true)| ≤ |a2-b2| * L2 + |a3-b3| * L3 + |a4-b4| * L4 := by
    apply interp3_lipschitz
    · exact ha2
    · exact ha3
    · exact ha4
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hf2 true
    · exact hf3 true
    · exact hf4 true
  have hc : |interp3 b2 b3 b4 (f true)-interp3 b2 b3 b4 (f false)| ≤ L1 := by
    apply interp3_close
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hf1
  have h := mix_step (u := b1) ha1 hfalse htrue hc
  simpa only [interp4, add_comm, add_left_comm, add_assoc] using h

theorem interp5_lipschitz (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 L1 L2 L3 L4 L5 : ℝ) (f : Bool → Bool → Bool → Bool → Bool → ℝ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1)
    (ha3 : 0 ≤ a3 ∧ a3 ≤ 1)
    (ha4 : 0 ≤ a4 ∧ a4 ≤ 1)
    (ha5 : 0 ≤ a5 ∧ a5 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hb2 : 0 ≤ b2 ∧ b2 ≤ 1)
    (hb3 : 0 ≤ b3 ∧ b3 ≤ 1)
    (hb4 : 0 ≤ b4 ∧ b4 ≤ 1)
    (hb5 : 0 ≤ b5 ∧ b5 ≤ 1)
    (hf1 : ∀ x2 x3 x4 x5, |f true x2 x3 x4 x5-f false x2 x3 x4 x5| ≤ L1)
    (hf2 : ∀ x1 x3 x4 x5, |f x1 true x3 x4 x5-f x1 false x3 x4 x5| ≤ L2)
    (hf3 : ∀ x1 x2 x4 x5, |f x1 x2 true x4 x5-f x1 x2 false x4 x5| ≤ L3)
    (hf4 : ∀ x1 x2 x3 x5, |f x1 x2 x3 true x5-f x1 x2 x3 false x5| ≤ L4)
    (hf5 : ∀ x1 x2 x3 x4, |f x1 x2 x3 x4 true-f x1 x2 x3 x4 false| ≤ L5)
    : |interp5 a1 a2 a3 a4 a5 f-interp5 b1 b2 b3 b4 b5 f| ≤ |a1-b1| * L1 + |a2-b2| * L2 + |a3-b3| * L3 + |a4-b4| * L4 + |a5-b5| * L5 := by
  have hfalse : |interp4 a2 a3 a4 a5 (f false)-interp4 b2 b3 b4 b5 (f false)| ≤ |a2-b2| * L2 + |a3-b3| * L3 + |a4-b4| * L4 + |a5-b5| * L5 := by
    apply interp4_lipschitz
    · exact ha2
    · exact ha3
    · exact ha4
    · exact ha5
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hf2 false
    · exact hf3 false
    · exact hf4 false
    · exact hf5 false
  have htrue : |interp4 a2 a3 a4 a5 (f true)-interp4 b2 b3 b4 b5 (f true)| ≤ |a2-b2| * L2 + |a3-b3| * L3 + |a4-b4| * L4 + |a5-b5| * L5 := by
    apply interp4_lipschitz
    · exact ha2
    · exact ha3
    · exact ha4
    · exact ha5
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hf2 true
    · exact hf3 true
    · exact hf4 true
    · exact hf5 true
  have hc : |interp4 b2 b3 b4 b5 (f true)-interp4 b2 b3 b4 b5 (f false)| ≤ L1 := by
    apply interp4_close
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hf1
  have h := mix_step (u := b1) ha1 hfalse htrue hc
  simpa only [interp5, add_comm, add_left_comm, add_assoc] using h

theorem corner_slope0 (f : Outcome → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (b c d e : Bool) :
    |cornerValue f true b c d e-cornerValue f false b c d e| ≤ 1/4 := by
  rcases hf 0 with ⟨h00,h01⟩
  rcases hf 1 with ⟨h10,h11⟩
  rcases hf 2 with ⟨h20,h21⟩
  rcases hf 3 with ⟨h30,h31⟩
  cases b <;> cases c <;> cases d <;> cases e
  all_goals norm_num [cornerValue, corner, expected, prob0, prob1, prob2, prob3, fidelity]
  all_goals rw [abs_le]
  all_goals constructor <;> linarith

theorem corner_slope1 (f : Outcome → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (a c d e : Bool) :
    |cornerValue f a true c d e-cornerValue f a false c d e| ≤ 1/4 := by
  rcases hf 0 with ⟨h00,h01⟩
  rcases hf 1 with ⟨h10,h11⟩
  rcases hf 2 with ⟨h20,h21⟩
  rcases hf 3 with ⟨h30,h31⟩
  cases a <;> cases c <;> cases d <;> cases e
  all_goals norm_num [cornerValue, corner, expected, prob0, prob1, prob2, prob3, fidelity]
  all_goals rw [abs_le]
  all_goals constructor <;> linarith

theorem corner_slope2 (f : Outcome → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (a b d e : Bool) :
    |cornerValue f a b true d e-cornerValue f a b false d e| ≤ 1/4 := by
  rcases hf 0 with ⟨h00,h01⟩
  rcases hf 1 with ⟨h10,h11⟩
  rcases hf 2 with ⟨h20,h21⟩
  rcases hf 3 with ⟨h30,h31⟩
  cases a <;> cases b <;> cases d <;> cases e
  all_goals norm_num [cornerValue, corner, expected, prob0, prob1, prob2, prob3, fidelity]
  all_goals rw [abs_le]
  all_goals constructor <;> linarith

theorem corner_slope3 (f : Outcome → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (a b c e : Bool) :
    |cornerValue f a b c true e-cornerValue f a b c false e| ≤ 1/4 := by
  rcases hf 0 with ⟨h00,h01⟩
  rcases hf 1 with ⟨h10,h11⟩
  rcases hf 2 with ⟨h20,h21⟩
  rcases hf 3 with ⟨h30,h31⟩
  cases a <;> cases b <;> cases c <;> cases e
  all_goals norm_num [cornerValue, corner, expected, prob0, prob1, prob2, prob3, fidelity]
  all_goals rw [abs_le]
  all_goals constructor <;> linarith

theorem corner_slope4 (f : Outcome → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (a b c d : Bool) :
    |cornerValue f a b c d true-cornerValue f a b c d false| ≤ 1/2 := by
  rcases hf 0 with ⟨h00,h01⟩
  rcases hf 1 with ⟨h10,h11⟩
  rcases hf 2 with ⟨h20,h21⟩
  rcases hf 3 with ⟨h30,h31⟩
  cases a <;> cases b <;> cases c <;> cases d
  all_goals norm_num [cornerValue, corner, expected, prob0, prob1, prob2, prob3, fidelity]
  all_goals rw [abs_le]
  all_goals constructor <;> linarith


theorem expected_lipschitz (p q : Params) (hp : Valid p) (hq : Valid q)
    (f : Outcome → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |expected p f-expected q f| ≤ weightedDistance p q := by
  rw [corner_interpolation, corner_interpolation]
  have h := interp5_lipschitz
    (2*p 0) (2*p 1) (2*p 2) (2*p 3) (2*p 4)
    (2*q 0) (2*q 1) (2*q 2) (2*q 3) (2*q 4)
    (1/4) (1/4) (1/4) (1/4) (1/2) (cornerValue f)
    (by constructor <;> linarith [(hp 0).1, (hp 0).2])
    (by constructor <;> linarith [(hp 1).1, (hp 1).2])
    (by constructor <;> linarith [(hp 2).1, (hp 2).2])
    (by constructor <;> linarith [(hp 3).1, (hp 3).2])
    (by constructor <;> linarith [(hp 4).1, (hp 4).2])
    (by constructor <;> linarith [(hq 0).1, (hq 0).2])
    (by constructor <;> linarith [(hq 1).1, (hq 1).2])
    (by constructor <;> linarith [(hq 2).1, (hq 2).2])
    (by constructor <;> linarith [(hq 3).1, (hq 3).2])
    (by constructor <;> linarith [(hq 4).1, (hq 4).2])
    (corner_slope0 f hf) (corner_slope1 f hf) (corner_slope2 f hf)
    (corner_slope3 f hf) (corner_slope4 f hf)
  have habs (x y : ℝ) : |2*x-2*y| = 2*|x-y| := by
    rw [show 2*x-2*y = 2*(x-y) by ring, abs_mul]
    norm_num
  simp only [habs] at h
  unfold weightedDistance
  nlinarith [h]

theorem weightedDistance_le (p q : Params) (h : ℝ) (hc : Close p q h) :
    weightedDistance p q ≤ 3*h := by
  unfold weightedDistance
  linarith [hc 0, hc 1, hc 2, hc 3, hc 4]

theorem sample_range (n : ℕ) (p : Params) (hp : Valid p)
    (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) :
    0 ≤ sample n p f ∧ sample n p f ≤ 1 := by
  induction n generalizing f with
  | zero => exact hf []
  | succ n ih =>
      apply expected_range p hp
      intro a
      exact ih _ (fun xs => hf (a::xs))

theorem sample_scale (n : ℕ) (p : Params) (f : List Outcome → ℝ) (t : ℝ) :
    sample n p (fun xs => t*f xs) = t*sample n p f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [sample, ih, expected_scale]

theorem sample_const (n : ℕ) (p : Params) (t : ℝ) :
    sample n p (fun _ => t) = t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sample, ih, expected_const]

theorem sample_lipschitz (n : ℕ) (p q : Params) (hp : Valid p) (hq : Valid q)
    (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) :
    |sample n p f-sample n q f| ≤ (n : ℝ)*weightedDistance p q := by
  induction n generalizing f with
  | zero => simp [sample]
  | succ n ih =>
      let fp : Outcome → ℝ := fun a => sample n p (fun xs => f (a::xs))
      let fq : Outcome → ℝ := fun a => sample n q (fun xs => f (a::xs))
      have h1 : |expected p fp-expected p fq| ≤ (n : ℝ)*weightedDistance p q :=
        expected_close p hp fp fq _ (fun a => ih _ (fun xs => hf (a::xs)))
      have h2 : |expected p fq-expected q fq| ≤ weightedDistance p q :=
        expected_lipschitz p q hp hq fq (fun a =>
          sample_range n q hq _ (fun xs => hf (a::xs)))
      have h3 := (abs_sub_le (expected p fp) (expected p fq) (expected q fq)).trans
        (add_le_add h1 h2)
      simpa only [sample, Nat.cast_add, Nat.cast_one, add_mul, one_mul, fp, fq] using h3

theorem sample_supnorm (n : ℕ) (p q : Params) (hp : Valid p) (hq : Valid q)
    (h : ℝ) (hc : Close p q h) (f : List Outcome → ℝ)
    (hf : ∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) :
    |sample n p f-sample n q f| ≤ 3*(n : ℝ)*h := by
  calc
    _ ≤ (n : ℝ)*weightedDistance p q := sample_lipschitz n p q hp hq f hf
    _ ≤ (n : ℝ)*(3*h) := mul_le_mul_of_nonneg_left (weightedDistance_le p q h hc) (by positivity)
    _ = _ := by ring

end QuartetDesign
