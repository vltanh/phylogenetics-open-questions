import IntegerPAM.Defs

noncomputable section
open scoped BigOperators Topology
open Filter
namespace IntegerPAM

 def lowerMass (f : ExpPoly) (root : ℝ) : ℝ :=
  ∑ b ∈ f.coeff.support.erase root, |f.coeff b|

/-- Finite, directly checkable dominance data; no eventual-sign premise is stored. -/
structure TailCertificate (f : ExpPoly) where
  root : ℝ
  ratio : ℝ
  start : ℕ
  root_mem : root ∈ f.coeff.support
  positive : PositiveBases f
  ratio_nonneg : 0 ≤ ratio
  ratio_lt_one : ratio < 1
  lower_bound : ∀ b ∈ f.coeff.support.erase root, b ≤ ratio * root
  small : lowerMass f root * ratio ^ start < |f.coeff root|

 theorem lowerMass_nonneg (f : ExpPoly) (root : ℝ) : 0 ≤ lowerMass f root := by
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

 theorem tail_error (f : ExpPoly) (c : TailCertificate f) (n : ℕ) :
    |eval f n - f.coeff c.root * c.root ^ n| ≤
      lowerMass f c.root * c.ratio ^ n * c.root ^ n := by
  classical
  have hroot : 0 < c.root := positive_support c.positive c.root_mem
  have hdecomp : eval f n = f.coeff c.root * c.root ^ n +
      ∑ b ∈ f.coeff.support.erase c.root, f.coeff b * b ^ n := by
    rw [eval_sum]
    exact (Finset.add_sum_erase f.coeff.support
      (fun b => f.coeff b * b ^ n) c.root_mem).symm
  rw [hdecomp, add_sub_cancel_left]
  calc
    |∑ b ∈ f.coeff.support.erase c.root, f.coeff b * b ^ n| ≤
        ∑ b ∈ f.coeff.support.erase c.root, |f.coeff b * b ^ n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ f.coeff.support.erase c.root,
        |f.coeff b| * (c.ratio * c.root) ^ n := by
      apply Finset.sum_le_sum
      intro b hb
      have hbpos := positive_support c.positive (Finset.mem_of_mem_erase hb)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hbpos.le n)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hbpos.le (c.lower_bound b hb) n) (abs_nonneg _)
    _ = lowerMass f c.root * c.ratio ^ n * c.root ^ n := by
      simp only [mul_pow, ← Finset.sum_mul, lowerMass]
      ring

 theorem tail_error_strict (f : ExpPoly) (c : TailCertificate f)
    (n : ℕ) (hn : c.start ≤ n) :
    |eval f n - f.coeff c.root * c.root ^ n| < |f.coeff c.root| * c.root ^ n := by
  have hr := positive_support c.positive c.root_mem
  have hpow := pow_le_pow_of_le_one c.ratio_nonneg c.ratio_lt_one.le hn
  calc
    |eval f n - f.coeff c.root * c.root ^ n| ≤
        lowerMass f c.root * c.ratio ^ n * c.root ^ n := tail_error f c n
    _ ≤ lowerMass f c.root * c.ratio ^ c.start * c.root ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (lowerMass_nonneg f c.root))
        (pow_nonneg hr.le n)
    _ < |f.coeff c.root| * c.root ^ n :=
      mul_lt_mul_of_pos_right c.small (pow_pos hr n)

/-- The certificate proves both strict signs, and therefore all exact ties. -/
 theorem tail_sign (f : ExpPoly) (c : TailCertificate f)
    (n : ℕ) (hn : c.start ≤ n) :
    (0 < eval f n ↔ 0 < f.coeff c.root) ∧
    (eval f n < 0 ↔ f.coeff c.root < 0) := by
  have hne : f.coeff c.root ≠ 0 := Finsupp.mem_support_iff.mp c.root_mem
  have hp : 0 < c.root ^ n := pow_pos (positive_support c.positive c.root_mem) n
  have he := tail_error_strict f c n hn
  rcases lt_or_gt_of_ne hne with ha | ha
  · rw [abs_of_neg ha] at he
    have hf : eval f n < 0 := by
      have hu := (abs_lt.mp he).2
      nlinarith
    exact ⟨iff_of_false (not_lt.mpr hf.le) (not_lt.mpr ha.le), iff_of_true hf ha⟩
  · rw [abs_of_pos ha] at he
    have hf : 0 < eval f n := by
      have hl := (abs_lt.mp he).1
      nlinarith
    exact ⟨iff_of_true hf ha, iff_of_false (not_lt.mpr hf.le) (not_lt.mpr ha.le)⟩

/-- Every nonzero exactly grouped polynomial on positive bases has such finite data. -/
 theorem tail_exists (f : ExpPoly) (hpositive : PositiveBases f) (hf : f ≠ 0) :
    Nonempty (TailCertificate f) := by
  classical
  have hs : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro hz
    exact hf (MonoidAlgebra.coeff_eq_zero.mp hz))
  let root := f.coeff.support.max' hs
  have hmem : root ∈ f.coeff.support := Finset.max'_mem _ _
  have hr : 0 < root := positive_support hpositive hmem
  have ha : 0 < |f.coeff root| := abs_pos.mpr (Finsupp.mem_support_iff.mp hmem)
  have hmax : ∀ b ∈ f.coeff.support.erase root, b < root := by
    intro b hb
    exact lt_of_le_of_ne (Finset.le_max' _ b (Finset.mem_of_mem_erase hb))
      (Finset.ne_of_mem_erase hb)
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ b ∈ f.coeff.support.erase root, b ≤ q * root := by
    by_cases hlow : (f.coeff.support.erase root).Nonempty
    · let r := (f.coeff.support.erase root).max' hlow
      have hrmem : r ∈ f.coeff.support.erase root := Finset.max'_mem _ _
      have hrpos : 0 < r := positive_support hpositive (Finset.mem_of_mem_erase hrmem)
      refine ⟨r / root, (div_pos hrpos hr).le, (div_lt_one hr).mpr (hmax r hrmem), ?_⟩
      intro b hb
      rw [div_mul_cancel₀ _ hr.ne']
      exact Finset.le_max' _ b hb
    · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
      intro b hb
      exact False.elim (hlow ⟨b, hb⟩)
  have hlim : Tendsto (fun n : ℕ => lowerMass f root * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (lowerMass f root)
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_lt_nhds ha)).exists
  exact ⟨⟨root, q, N, hmem, hpositive, hq0, hq1, hq, hN⟩⟩

 theorem comparison_stabilizes (f : ExpPoly) (hf : PositiveBases f) :
    ∃ N : ℕ, ∀ n, N ≤ n → (eval f n ≤ 0 ↔ eval f N ≤ 0) := by
  by_cases hz : f = 0
  · exact ⟨0, by simp [hz]⟩
  · obtain ⟨c⟩ := tail_exists f hf hz
    refine ⟨c.start, ?_⟩
    intro n hn
    have h1 := (tail_sign f c n hn).1
    have h2 := (tail_sign f c c.start le_rfl).1
    simpa only [not_lt] using (not_congr (h1.trans h2.symm))

 theorem family_stabilizes {A : Type*} [Finite A] (L : A → ExpPoly)
    (hL : ∀ a, PositiveBases (L a)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a b,
      (eval (L a) n ≤ eval (L b) n ↔ eval (L a) N ≤ eval (L b) N) := by
  classical
  choose bound hbound using fun a b =>
    comparison_stabilizes (L a - L b) (positive_sub (hL a) (hL b))
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ a b,
      eval (L a - L b) n ≤ 0 ↔ eval (L a - L b) (bound a b) ≤ 0 := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    exact eventually_atTop.mpr ⟨bound a b, hbound a b⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, ?_⟩
  intro n hn a b
  have h := (hN n hn a b).trans (hN N le_rfl a b).symm
  simpa only [eval_sub, sub_nonpos] using h

 theorem optimizer_parity {A : Type*} [Finite A] (L : A → ExpPoly) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      (Optimal L (2 * n + 1) a ↔ Optimal L (2 * N + 1) a) ∧
      (Optimal L (2 * n + 2) a ↔ Optimal L (2 * N + 2) a) := by
  obtain ⟨N₁, h₁⟩ := family_stabilizes (fun a => subsequence 2 1 (L a))
    (fun a => parity_positive 1 (by omega) (L a))
  obtain ⟨N₂, h₂⟩ := family_stabilizes (fun a => subsequence 2 2 (L a))
    (fun a => parity_positive 2 (by omega) (L a))
  let N := max N₁ N₂
  refine ⟨N, ?_⟩
  intro n hn a
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  constructor
  · unfold Optimal
    apply forall_congr'
    intro b
    have h := (h₁ n hn₁ b a).trans (h₁ N (le_max_left _ _) b a).symm
    simpa only [eval_subsequence] using h
  · unfold Optimal
    apply forall_congr'
    intro b
    have h := (h₂ n hn₂ b a).trans (h₂ N (le_max_right _ _) b a).symm
    simpa only [eval_subsequence] using h

 theorem optimizer_constant {A : Type*} [Finite A] (L : A → ExpPoly)
    (hL : ∀ a, NonnegativeBases (L a)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ a,
      Optimal L (n + 1) a ↔ Optimal L (N + 1) a := by
  obtain ⟨N, hN⟩ := family_stabilizes (fun a => subsequence 1 1 (L a))
    (fun a => shifted_positive (hL a))
  refine ⟨N, ?_⟩
  intro n hn a
  unfold Optimal
  apply forall_congr'
  intro b
  simpa only [eval_subsequence, one_mul] using hN n hn b a

end IntegerPAM
