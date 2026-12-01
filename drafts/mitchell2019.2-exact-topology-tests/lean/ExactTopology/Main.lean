module

public import ExactTopology.Defs

@[expose] public section

namespace ExactTopology

open scoped BigOperators

theorem star_admissible : Admissible (fun _ => 1 / 3) (fun _ => 1 / 3) := by
  intro k
  norm_num

theorem expectation_const (b c : ℕ → ℝ) (n : ℕ) (a : ℝ) (x : Counts) :
    expectation b c n (fun _ => a) x = a := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [expectation, ih]; ring

theorem expectation_mono (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    {f g : Counts → ℝ} (hfg : ∀ x, f x ≤ g x) (x : Counts) :
    expectation b c n f x ≤ expectation b c n g x := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ n ih =>
      rcases h n with ⟨hb, hb', hc, hc'⟩
      have ha : 0 ≤ 1 - b n - c n := by linarith
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (ih (step0 x)) ha)
          (mul_le_mul_of_nonneg_left (ih (step1 x)) hb))
        (mul_le_mul_of_nonneg_left (ih (step2 x)) hc)

theorem expectation_bounds (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    (f : Counts → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Counts) :
    0 ≤ expectation b c n f x ∧ expectation b c n f x ≤ 1 := by
  constructor
  · simpa only [expectation_const] using
      expectation_mono b c h n (fun x => (hf x).1) x
  · simpa only [expectation_const] using
      expectation_mono b c h n (fun x => (hf x).2) x

/-- The induction is the finite product-probability law, with no asymptotic assumption. -/
theorem expectation_down (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    {f : Counts → ℝ} (hf : Down f) : Down (expectation b c n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      intro x
      rcases h n with ⟨hb, hb', hc, hc'⟩
      have ha : 0 ≤ 1 - b n - c n := by linarith
      constructor
      · have h0 := mul_le_mul_of_nonneg_left (ih (step0 x)).1 ha
        have h1 := mul_le_mul_of_nonneg_left (ih (step1 x)).1 hb
        have h2 := mul_le_mul_of_nonneg_left (ih (step2 x)).1 hc
        simpa only [expectation, step0, step1, step2, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using add_le_add (add_le_add h0 h1) h2
      · have h0 := mul_le_mul_of_nonneg_left (ih (step0 x)).2 ha
        have h1 := mul_le_mul_of_nonneg_left (ih (step1 x)).2 hb
        have h2 := mul_le_mul_of_nonneg_left (ih (step2 x)).2 hc
        simpa only [expectation, step0, step1, step2, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using add_le_add (add_le_add h0 h1) h2

/-- Main stochastic-order theorem, including locus-dependent unequal rival frequencies. -/
theorem star_least_favorable (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    {f : Counts → ℝ} (hf : Down f) (x : Counts) :
    expectation b c n f x ≤ star n f x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
      rcases h n with ⟨hb, hb', hc, hc'⟩
      have ha : 0 ≤ 1 - b n - c n := by linarith
      have h0 := mul_le_mul_of_nonneg_left (ih (step0 x)) ha
      have h1 := mul_le_mul_of_nonneg_left (ih (step1 x)) hb
      have h2 := mul_le_mul_of_nonneg_left (ih (step2 x)) hc
      have hd := expectation_down (fun _ => 1 / 3) (fun _ => 1 / 3)
        star_admissible n hf x
      have d1 : star n f (step0 x) ≤ star n f (step1 x) := hd.1
      have d2 : star n f (step0 x) ≤ star n f (step2 x) := hd.2
      have q1 := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr d1)
      have q2 := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr d2)
      change (1 - b n - c n) * expectation b c n f (step0 x) +
        b n * expectation b c n f (step1 x) +
        c n * expectation b c n f (step2 x) ≤
        (1 - (1 / 3 : ℝ) - 1 / 3) * star n f (step0 x) +
        (1 / 3 : ℝ) * star n f (step1 x) + (1 / 3 : ℝ) * star n f (step2 x)
      nlinarith

theorem likelihood_nonneg (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ likelihood n k p := by
  unfold likelihood
  positivity

theorem likelihood_le_one (n k : ℕ) {p : ℝ}
    (hp : (1 / 3 : ℝ) ≤ p) (hp' : p ≤ 1) : likelihood n k p ≤ 1 := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ (1 - p) / 2 := by linarith
  have hq1 : (1 - p) / 2 ≤ 1 := by linarith
  have h1 := pow_le_one₀ (n := min k n) hp0 hp'
  have h2 := pow_le_one₀ (n := n - min k n) hq0 hq1
  have h3 := pow_nonneg hp0 (min k n)
  have h4 := pow_nonneg hq0 (n - min k n)
  unfold likelihood
  nlinarith

theorem profile_bdd (n k : ℕ) :
    BddAbove {y : ℝ | ∃ p : ℝ, (1 / 3 : ℝ) ≤ p ∧ p ≤ 1 ∧ y = likelihood n k p} := by
  refine ⟨1, ?_⟩
  rintro y ⟨p, hp, hp', rfl⟩
  exact likelihood_le_one n k hp hp'

theorem profile_nonempty (n k : ℕ) :
    {y : ℝ | ∃ p : ℝ, (1 / 3 : ℝ) ≤ p ∧ p ≤ 1 ∧ y = likelihood n k p}.Nonempty := by
  exact ⟨likelihood n k (1 / 3), 1 / 3, le_rfl, by norm_num, rfl⟩

theorem profile_pos (n k : ℕ) : 0 < profile n k := by
  have hpos : 0 < likelihood n k (1 / 3) := by unfold likelihood; positivity
  exact lt_of_lt_of_le hpos (le_csSup (profile_bdd n k)
    ⟨1 / 3, le_rfl, by norm_num, rfl⟩)

theorem likelihood_mono_count {n k l : ℕ} (hkl : k ≤ l) (hln : l ≤ n)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    a ^ k * b ^ (n - k) ≤ a ^ l * b ^ (n - l) := by
  have ha : 0 ≤ a := le_trans hb hab
  have he1 : l = k + (l - k) := by omega
  have he2 : n - k = (n - l) + (l - k) := by omega
  calc
    a ^ k * b ^ (n - k) = (a ^ k * b ^ (n - l)) * b ^ (l - k) := by
      rw [he2, pow_add]; ring
    _ ≤ (a ^ k * b ^ (n - l)) * a ^ (l - k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab _)
        (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))
    _ = a ^ (k + (l - k)) * b ^ (n - l) := by rw [pow_add]; ring
    _ = a ^ l * b ^ (n - l) := by rw [← he1]

theorem profile_monotone (n : ℕ) : Monotone (profile n) := by
  intro k l hkl
  apply csSup_le (profile_nonempty n k)
  rintro y ⟨p, hp, hp', rfl⟩
  have hq : 0 ≤ (1 - p) / 2 := by linarith
  have hqp : (1 - p) / 2 ≤ p := by linarith
  have hcount : min k n ≤ min l n := min_le_min_right n hkl
  exact le_trans (likelihood_mono_count hcount (min_le_right l n) hq hqp)
    (le_csSup (profile_bdd n l) ⟨p, hp, hp', rfl⟩)

theorem softScore_down {F : ℕ → ℝ} (hm : Monotone F) (hp : ∀ k, 0 < F k) :
    Down (softScore F) := by
  intro x
  have ha : F x.1 ≤ F (x.1 + 1) := hm (Nat.le_succ _)
  have hb : F x.2.1 ≤ F (x.2.1 + 1) := hm (Nat.le_succ _)
  have hc : F x.2.2 ≤ F (x.2.2 + 1) := hm (Nat.le_succ _)
  constructor
  · exact max_le_max le_rfl (div_le_div₀
      (le_max_of_le_left (hp (x.2.1 + 1)).le) (max_le_max hb le_rfl) (hp x.1) ha)
  · exact max_le_max le_rfl (div_le_div₀
      (le_max_of_le_left (hp x.2.1).le) (max_le_max le_rfl hc) (hp x.1) ha)

theorem softLRT_down (n : ℕ) : Down (softLRT n) :=
  softScore_down (profile_monotone n) (profile_pos n)

theorem rejectGE_monotone (t : ℝ) : Monotone (fun s : ℝ => if t ≤ s then (1 : ℝ) else 0) := by
  intro a b hab
  change (if t ≤ a then (1 : ℝ) else 0) ≤ (if t ≤ b then 1 else 0)
  by_cases ha : t ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : t ≤ b <;> simp [ha, hb]

theorem rejectGE_down (t : ℝ) {score : Counts → ℝ} (h : Down score) :
    Down (rejectGE t score) := by
  intro x
  exact ⟨rejectGE_monotone t (h x).1, rejectGE_monotone t (h x).2⟩

/-- Finite-sample null tail bound; attained by the star for every threshold. -/
theorem soft_tail_bound (n : ℕ) (b c : ℕ → ℝ) (h : Admissible b c) (t : ℝ) :
    softSize n b c t ≤ softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t :=
  star_least_favorable b c h n (rejectGE_down t (softLRT_down n)) (0, 0, 0)

theorem calibrated_soft_test (n : ℕ) (b c : ℕ → ℝ) (h : Admissible b c)
    (t α : ℝ) (hcal : softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t ≤ α) :
    softSize n b c t ≤ α :=
  le_trans (soft_tail_bound n b c h t) hcal

/-- The homogeneous MSC ray is contained in the larger null class. -/
theorem msc_ray_admissible {p : ℝ} (hp : (1 / 3 : ℝ) ≤ p) (hp' : p ≤ 1) :
    Admissible (fun _ => (1 - p) / 2) (fun _ => (1 - p) / 2) := by
  intro k
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem soft_msc_uniform (n : ℕ) {p : ℝ} (hp : (1 / 3 : ℝ) ≤ p) (hp' : p ≤ 1)
    (t : ℝ) :
    softSize n (fun _ => (1 - p) / 2) (fun _ => (1 - p) / 2) t ≤
      softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t :=
  soft_tail_bound n _ _ (msc_ray_admissible hp hp') t

theorem monotone_max {F : ℕ → ℝ} (h : Monotone F) (a b : ℕ) :
    F (max a b) = max (F a) (F b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (h hab)]
  · rw [max_eq_left hba, max_eq_left (h hba)]

theorem hardLRT_max_count (n : ℕ) (x : Counts) :
    hardLRT n x = profile n (max x.1 (max x.2.1 x.2.2)) / ((1 / 3 : ℝ) ^ n) := by
  simp only [hardLRT, monotone_max (profile_monotone n)]

/-- Classical discrete calibration, included to make the p-value convention explicit. -/
theorem discrete_tail_valid {Ω : Type*} [DecidableEq Ω] (s : Finset Ω)
    (w score : Ω → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (α : ℝ) (hα : 0 ≤ α) :
    (∑ x ∈ s.filter (fun x => tailMass s w score (score x) ≤ α), w x) ≤ α := by
  classical
  let r := s.filter (fun x => tailMass s w score (score x) ≤ α)
  change (∑ x ∈ r, w x) ≤ α
  by_cases hne : r.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image r score hne
    have hsub : r ⊆ s.filter (fun x => score a ≤ score x) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hmin x hx⟩
    have hle : (∑ x ∈ r, w x) ≤ tailMass s w score (score a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x hx _ => hw x (Finset.mem_filter.mp hx).1)
    exact hle.trans (Finset.mem_filter.mp ha).2
  · have he : r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa only [he, Finset.sum_empty] using hα

end ExactTopology
