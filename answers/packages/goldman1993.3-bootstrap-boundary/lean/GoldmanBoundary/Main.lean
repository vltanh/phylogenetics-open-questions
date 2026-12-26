module

public import GoldmanBoundary.Defs

@[expose] public section

open scoped BigOperators
open Filter GoldmanBoundary

namespace GoldmanBoundaryChallenge

theorem one_site_separates_constants {A : Type} (constant : A → Prop)
    (laws : Set (A → ℝ))
    (hconstant : ∀ a, constant a → sSup ((fun p : A → ℝ => p a) '' laws) = 1/4)
    (hother : ∀ a, ¬constant a →
      0 < sSup ((fun p : A → ℝ => p a) '' laws) ∧
        sSup ((fun p : A → ℝ => p a) '' laws) ≤ 1/16) (a : A) :
    oneSiteGain laws a = 2 * Real.log 4 ↔ constant a := by
  have hLog : -2 * Real.log (1/4 : ℝ) = 2 * Real.log 4 := by
    rw [one_div, Real.log_inv]
    ring
  constructor
  · intro he
    by_contra h
    obtain ⟨hPos, hUpper⟩ := hother a h
    have hLt : sSup ((fun p : A → ℝ => p a) '' laws) < 1/4 := hUpper.trans_lt (by norm_num)
    have hlog := Real.log_lt_log hPos hLt
    unfold oneSiteGain at he
    linarith
  · intro ha
    unfold oneSiteGain
    rw [hconstant a ha]
    exact hLog

private theorem mismatches_le {N : ℕ} (f : Fin N → Fin 16) : mismatches f ≤ N := by
  unfold mismatches
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin _))

private theorem iid_pair_factors {N : ℕ} (f : Fin N → Fin 16) (p : ℝ) :
    iidLaw (nucleotidePairLaw p) f =
      (p / 12)^mismatches f * ((1-p)/4)^(N-mismatches f) := by
  classical
  let sel : Fin N → Prop := fun i => 4 ≤ (f i).val
  have hCounts : (Finset.univ.filter (fun i => ¬ sel i)).card = N - mismatches f := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) sel
    change mismatches f + (Finset.univ.filter (fun i => ¬ sel i)).card = _ at h
    simp at h
    omega
  have hpTerm : (∏ i ∈ Finset.univ.filter sel, nucleotidePairLaw p (f i)) =
      ∏ _i ∈ Finset.univ.filter sel, p / 12 := by
    apply Finset.prod_congr rfl
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    unfold sel at hp
    simp [nucleotidePairLaw, not_lt_of_ge hp]
  have hqTerm : (∏ i ∈ Finset.univ.filter (fun i => ¬ sel i), nucleotidePairLaw p (f i)) =
      ∏ _i ∈ Finset.univ.filter (fun i => ¬ sel i), (1-p)/4 := by
    apply Finset.prod_congr rfl
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    unfold sel at hp
    simp [nucleotidePairLaw, Nat.lt_of_not_ge hp]
  unfold iidLaw
  rw [← Finset.prod_filter_mul_prod_filter_not (p := sel), hpTerm, hqTerm,
    Finset.prod_const, Finset.prod_const, hCounts]
  rfl

private theorem capped_binomial_max {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (3/4)) :
    let b := min ((k : ℝ) / N) (3/4)
    p^k * (1-p)^(N-k) ≤ b^k * (1-b)^(N-k) := by
  dsimp only
  let b := min ((k : ℝ) / N) (3/4)
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  by_cases hk0 : k = 0
  · subst k
    have hb : (min (0 : ℝ) (3/4)) = 0 := min_eq_left (by norm_num)
    simpa [hb] using pow_le_one₀ hp1.le (by linarith : 1 - p ≤ 1) (n := N)
  · have hkPos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hb0 : 0 < b := lt_min (div_pos hkPos hNreal) (by norm_num)
    have hb1 : 0 < 1 - b := by
      have hbCap : b ≤ (3 : ℝ) / 4 := min_le_right _ _
      linarith
    by_cases hpzero : p = 0
    · simpa [hpzero, zero_pow hk0] using mul_nonneg (pow_nonneg hb0.le k) (pow_nonneg hb1.le (N-k))
    · have hpPositive : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpzero)
      have hNdiff : ((N-k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub hk
      have hg₀ := Real.log_le_sub_one_of_pos (div_pos hpPositive hb0)
      have hg₁ := Real.log_le_sub_one_of_pos (div_pos hp1 hb1)
      have hCoeff := add_le_add (mul_le_mul_of_nonneg_left hg₀ hkPos.le)
        (mul_le_mul_of_nonneg_left hg₁ (Nat.cast_nonneg (N-k)))
      have hLinear : (k : ℝ) * (p/b - 1) + ((N-k : ℕ) : ℝ) * ((1-p)/(1-b) - 1) =
          (((k : ℝ) - (N : ℝ)*b) * (p-b)) / (b*(1-b)) := by
        rw [hNdiff]
        field_simp [hb0.ne', hb1.ne'] <;> ring
      have topNonpos : ((k : ℝ) - (N : ℝ)*b) * (p-b) ≤ 0 := by
        rcases le_total ((k : ℝ)/N) (3/4) with he | he
        · have hb : b = (k : ℝ)/N := min_eq_left he
          have hEquality : (k : ℝ) - (N : ℝ)*b = 0 := by rw [hb]; field_simp; ring
          rw [hEquality, zero_mul]
        · have hb : b = 3/4 := min_eq_right he
          have hh := (le_div_iff₀ hNreal).mp he
          rw [hb]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hp.2])
      have hLog : Real.log (p^k * (1-p)^(N-k)) ≤ Real.log (b^k * (1-b)^(N-k)) := by
        rw [hLinear] at hCoeff
        have hNonpos := div_nonpos_of_nonpos_of_nonneg topNonpos (mul_nonneg hb0.le hb1.le)
        rw [Real.log_div hpPositive.ne' hb0.ne', Real.log_div hp1.ne' hb1.ne'] at hCoeff
        rw [Real.log_mul (pow_ne_zero _ hpPositive.ne') (pow_ne_zero _ hp1.ne'),
          Real.log_mul (pow_ne_zero _ hb0.ne') (pow_ne_zero _ hb1.ne'), Real.log_pow,
          Real.log_pow, Real.log_pow, Real.log_pow]
        linarith
      exact (Real.log_le_log_iff (mul_pos (pow_pos hpPositive _) (pow_pos hp1 _))
        (mul_pos (pow_pos hb0 _) (pow_pos hb1 _))).mp hLog

theorem fitted_rate_maximizes_likelihood {N : ℕ} (hN : 0 < N) (f : Fin N → Fin 16) :
    IsGreatest ((fun p => iidLaw (nucleotidePairLaw p) f) '' Set.Icc (0:ℝ) (3/4))
      (iidLaw (nucleotidePairLaw (fittedP f)) f) := by
  have h0 : 0 ≤ fittedP f := by unfold fittedP; positivity
  have h1 : fittedP f ≤ (3:ℝ)/4 := min_le_right _ _
  refine ⟨⟨fittedP f, ⟨h0, h1⟩, rfl⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  change iidLaw (nucleotidePairLaw p) f ≤ iidLaw (nucleotidePairLaw (fittedP f)) f
  simp only [iid_pair_factors, div_pow, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact capped_binomial_max hN (mismatches_le f) p hp

theorem tail_mixture (N : ℕ) (p x : ℝ) (hp : p ∈ Set.Icc (0:ℝ) (3/4)) :
    upperTail (N := N) p x =
      ∑ k : Fin (N+1), (N.choose k.val : ℝ) * p^k.val * (1-p)^(N-k.val) *
        conditionalWeight N k x := by
  classical
  let category (f : Fin N → Fin 16) : Fin (N + 1) :=
    ⟨mismatches f, Nat.lt_succ_of_le (mismatches_le f)⟩
  let weight (k : Fin (N + 1)) : ℝ := (p / 12)^k.val * ((1 - p) / 4)^(N-k.val)
  let takeTail (f : Fin N → Fin 16) := x ≤ discrepancy f
  unfold upperTail probabilityOf
  rw [← Finset.sum_fiberwise_of_maps_to (g := category) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro k _
  have hCategory (f : Fin N → Fin 16) :
      category f = k ↔ mismatches f = k.val := Fin.ext_iff
  have hGroup :
      (∑ f : Fin N → Fin 16 with category f = k,
        if takeTail f then iidLaw (nucleotidePairLaw p) f else 0) =
        (∑ f : Fin N → Fin 16, if mismatches f = k.val ∧ takeTail f then (1:ℝ) else 0) *
          weight k := by
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hF : category f = k
    · have hk := (hCategory f).mp hF
      by_cases hT : takeTail f <;> simp [hF, hk, hT, weight, iid_pair_factors]
    · have hk : mismatches f ≠ k.val := fun he => hF ((hCategory f).mpr he)
      simp [hF, hk]
  change (∑ f : Fin N → Fin 16 with category f = k,
    if takeTail f then iidLaw (nucleotidePairLaw p) f else 0) = _
  rw [hGroup]
  unfold conditionalWeight
  have hChoose : (N.choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  simp only [weight, takeTail, div_pow]
  field_simp

theorem six_site_rejection_table_mixture :
    let conditional : Fin 7 → ℚ :=
      ![19/1024, 1/16, 1/32, 43/2304, 71/2304, 211/3456, 1669/13824]
    (∑ k : Fin 7, (Nat.choose 6 k.val : ℚ) * (18/25)^k.val *
      (7/25)^(6-k.val) * conditional k) = 514305787 / 10000000000 ∧
      (1/20 : ℚ) < 514305787 / 10000000000 := by
  norm_num [Fin.sum_univ_succ, Nat.choose]

private theorem probability_mono {X : Type} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    probabilityOf w P ≤ probabilityOf w Q := by
  classical
  unfold probabilityOf
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq, hw x]

private theorem pointwise_tail_valid {X : Type} [Fintype X] (w stat : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (alpha : ℝ) (hAlpha : 0 ≤ alpha) :
    probabilityOf w (fun x => probabilityOf w (fun y => stat x ≤ stat y) ≤ alpha) ≤ alpha := by
  classical
  let rejected := Finset.univ.filter (fun x => probabilityOf w (fun y => stat x ≤ stat y) ≤ alpha)
  by_cases hr : rejected.Nonempty
  · obtain ⟨x, hx, hMin⟩ := Finset.exists_min_image rejected stat hr
    have hx' := (Finset.mem_filter.mp hx).2
    refine (probability_mono w hw (Q := fun y => stat x ≤ stat y) ?_).trans hx'
    exact fun y hy => hMin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  · have hn (x : X) : ¬ probabilityOf w (fun y => stat x ≤ stat y) ≤ alpha := by
      intro hx
      exact hr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    change (∑ x, if probabilityOf w (fun y => stat x ≤ stat y) ≤ alpha then w x else 0) ≤ alpha
    simpa only [hn, if_false, Finset.sum_const_zero] using hAlpha

private theorem iid_nonnegative {A : Type} {N : ℕ} (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (f : Fin N → A) : 0 ≤ iidLaw p f :=
  Finset.prod_nonneg fun _ _ => hp _

private theorem total_iid {A : Type} [Fintype A] (p : A → ℝ) (hp : ∑ a, p a = 1) (N : ℕ) :
    ∑ f : Fin N → A, iidLaw p f = 1 := by
  classical
  unfold iidLaw
  rw [← Fintype.prod_sum]
  simp [hp]

private theorem pair_law_nonnegative (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (3/4)) (a : Fin 16) :
    0 ≤ nucleotidePairLaw p a := by
  have hl := hp.1
  have hu := hp.2
  unfold nucleotidePairLaw
  split
  · exact div_nonneg (by linarith) (by norm_num)
  · exact div_nonneg hl (by norm_num)

private theorem pair_law_total (p : ℝ) : ∑ a : Fin 16, nucleotidePairLaw p a = 1 := by
  norm_num [nucleotidePairLaw, Fin.sum_univ_succ]
  ring

theorem no_mismatch_probability (N : ℕ) (p : ℝ) :
    probabilityOf (iidLaw (N := N) (nucleotidePairLaw p)) (fun f => mismatches f = 0) =
      (1-p)^N := by
  classical
  let safeLaw (c : Fin 16) := if c.val < 4 then nucleotidePairLaw p c else 0
  have noMismatch (f : Fin N → Fin 16) :
      mismatches f = 0 ↔ ∀ i, (f i).val < 4 := by
    simp [mismatches, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have point (f : Fin N → Fin 16) :
      (if mismatches f = 0 then iidLaw (nucleotidePairLaw p) f else 0) = iidLaw safeLaw f := by
    by_cases h : mismatches f = 0
    · rw [if_pos h]
      unfold iidLaw
      apply Finset.prod_congr rfl
      intro i _
      simp [safeLaw, (noMismatch f).mp h i]
    · rw [if_neg h, iidLaw]
      have hh : ¬ ∀ i, (f i).val < 4 := fun hall => h ((noMismatch f).mpr hall)
      push_neg at hh
      obtain ⟨i, hi⟩ := hh
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [safeLaw, not_lt_of_ge hi]
  have hSum : ∑ c : Fin 16, safeLaw c = 1-p := by
    norm_num [safeLaw, nucleotidePairLaw, Fin.sum_univ_succ]
    ring
  calc
    _ = ∑ f : Fin N → Fin 16, iidLaw safeLaw f := by
      unfold probabilityOf
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : mismatches f = 0 <;> simpa [hf] using point f
    _ = _ := by
      unfold iidLaw
      rw [← Fintype.prod_sum]
      simp [hSum]

theorem finite_bootstrap_gap_from_no_mismatches (N : ℕ) (p x eps : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) (3/4))
    (hg : eps < |cdf N 0 x - cdf N p x|) :
    (1-p)^N ≤ probabilityOf (iidLaw (N := N) (nucleotidePairLaw p))
      (fun f => eps < |cdf N (fittedP f) x - cdf N p x|) := by
  rw [← no_mismatch_probability]
  apply probability_mono _ (iid_nonnegative _ (pair_law_nonnegative p hp))
  intro f hf
  have hFit : fittedP f = 0 := by norm_num [fittedP, hf]
  simpa [hFit] using hg

private theorem majorizes_tail (N : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (3/4))
    (f : Fin N → Fin 16) : upperTail (N := N) p (discrepancy f) ≤ compositeTail f := by
  unfold compositeTail
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    change probabilityOf (iidLaw (nucleotidePairLaw q)) (fun g : Fin N → Fin 16 => discrepancy f ≤ discrepancy g) ≤ 1
    calc
      _ ≤ probabilityOf (iidLaw (nucleotidePairLaw q)) (fun _ : Fin N → Fin 16 => True) :=
        probability_mono _ (iid_nonnegative _ (pair_law_nonnegative q hq)) (by simp)
      _ = 1 := by simpa [probabilityOf] using total_iid (nucleotidePairLaw q) (pair_law_total q) N
  · exact ⟨p, hp, rfl⟩

private noncomputable def fiberTail {X T : Type} [Fintype X] (group : X → T)
    (stat : X → ℝ) (x : X) : ℝ := by
  classical
  exact (((Finset.univ.filter (fun y => group y = group x ∧ stat x ≤ stat y)).card : ℝ) /
    ((Finset.univ.filter (fun y => group y = group x)).card : ℝ))

private theorem uniform_fiber_tail_valid {X T : Type} [Fintype X]
    (w : X → ℝ) (hw : Probability w) (group : X → T) (stat : X → ℝ)
    (same : ∀ x y, group x = group y → w x = w y) (alpha : ℝ) (hAlpha : 0 ≤ alpha) :
    probabilityOf w (fun x => fiberTail group stat x ≤ alpha) ≤ alpha := by
  classical
  let keys := (Finset.univ : Finset X).image group
  let S (t : T) := (Finset.univ : Finset X).filter (fun x => group x = t)
  let R (t : T) := (S t).filter (fun x => fiberTail group stat x ≤ alpha)
  have parts (F : X → ℝ) : ∑ t ∈ keys, ∑ x ∈ S t, F x = ∑ x, F x :=
    Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem group (Finset.mem_univ x)) F
  have hFib (t : T) (ht : t ∈ keys) :
      (∑ x ∈ S t, if fiberTail group stat x ≤ alpha then w x else 0) ≤ alpha * ∑ x ∈ S t, w x := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    have hMass (y : X) (hy : y ∈ S (group x)) : w y = w x :=
      same y x (Finset.mem_filter.mp hy).2
    have total :
        (∑ y ∈ S (group x), w y) = ((S (group x)).card : ℝ) * w x := by
      rw [Finset.sum_congr rfl hMass, Finset.sum_const, nsmul_eq_mul]
    have selected :
        (∑ y ∈ S (group x), if fiberTail group stat y ≤ alpha then w y else 0) =
        ((R (group x)).card : ℝ) * w x := by
      rw [← Finset.sum_filter, Finset.sum_congr rfl (fun y hy => hMass y (Finset.mem_filter.mp hy).1),
        Finset.sum_const, nsmul_eq_mul]
    rw [selected, total, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hw.1 x)
    by_cases hNonempty : (R (group x)).Nonempty
    · obtain ⟨y, hy, hMin⟩ := Finset.exists_min_image (R (group x)) stat hNonempty
      have hGroup := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hTail : fiberTail group stat y ≤ alpha := (Finset.mem_filter.mp hy).2
      have hSizeNat : 0 < (S (group x)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hSize : 0 < ((S (group x)).card : ℝ) := by exact_mod_cast hSizeNat
      unfold fiberTail at hTail
      rw [hGroup, div_le_iff₀ hSize] at hTail
      refine le_trans ?_ hTail
      have hSub : R (group x) ⊆ Finset.univ.filter (fun z => group z = group x ∧ stat y ≤ stat z) := by
        intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2, hMin z hz⟩
      exact_mod_cast Finset.card_le_card hSub
    · have he : R (group x) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNonempty
      simp [he, mul_nonneg hAlpha]
  unfold probabilityOf
  rw [← parts]
  calc
    _ ≤ ∑ t ∈ keys, alpha * ∑ x ∈ S t, w x := Finset.sum_le_sum hFib
    _ = alpha := by rw [← Finset.mul_sum, parts, hw.2, mul_one]

private theorem iid_equal_class_counts {A G : Type} [Fintype A] [DecidableEq G]
    {N : ℕ} (classOf : A → G) (p : A → ℝ)
    (inv : ∀ a b, classOf a = classOf b → p a = p b)
    (f g : Fin N → A) (h : equalityClass classOf f = equalityClass classOf g) :
    iidLaw p f = iidLaw p g := by
  classical
  let classes := (Finset.univ : Finset A).image classOf
  let u (c : G) := if he : ∃ a, classOf a = c then p (Classical.choose he) else 0
  have hu (a : A) : u (classOf a) = p a := by
    have he : ∃ b, classOf b = classOf a := ⟨a, rfl⟩
    have h := inv _ a (Classical.choose_spec he)
    simpa [u, he] using h
  have hForm (x : Fin N → A) :
      iidLaw p x = ∏ t ∈ classes, (u t) ^ equalityClass classOf x t := by
    have hInto (i : Fin N) (_ : i ∈ Finset.univ) : classOf (x i) ∈ classes :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    unfold iidLaw
    simp_rw [← hu]
    rw [← Finset.prod_fiberwise_of_maps_to' hInto u]
    apply Finset.prod_congr rfl
    intro t _
    simp [equalityClass, GoldmanBoundary.multiplicity]
  rw [hForm, hForm, h]

theorem invariant_conditional_tail {A G : Type} [Fintype A] [DecidableEq G]
    (N : ℕ) (classOf : A → G) (p : A → ℝ) (hp : Probability p)
    (hinvariant : ∀ a b, classOf a = classOf b → p a = p b)
    (stat : (Fin N → A) → ℝ) (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    probabilityOf (iidLaw p) (fun f => conditionalTail classOf stat f ≤ α) ≤ α := by
  classical
  have he (f : Fin N → A) :
      conditionalTail classOf stat f = fiberTail (equalityClass classOf) stat f := by
    simp only [conditionalTail, fiberTail, Finset.sum_boole]
  simp_rw [he]
  exact uniform_fiber_tail_valid (iidLaw p) ⟨iid_nonnegative p hp.1, total_iid p hp.2 N⟩
    (equalityClass classOf) stat (iid_equal_class_counts classOf p hinvariant) α hα.1

theorem composite_tail_valid (N : ℕ) (p α : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) (3/4)) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    probabilityOf (iidLaw (N := N) (nucleotidePairLaw p))
      (fun f => compositeTail f ≤ α) ≤ α := by
  refine (probability_mono _ (iid_nonnegative _ (pair_law_nonnegative p hp))
    (Q := fun f : Fin N → Fin 16 => upperTail (N := N) p (discrepancy f) ≤ α) ?_).trans ?_
  · intro f hf
    exact (majorizes_tail N p hp f).trans hf
  · exact pointwise_tail_valid _ (fun f : Fin N → Fin 16 => discrepancy f)
      (iid_nonnegative _ (pair_law_nonnegative p hp)) α hα.1

end GoldmanBoundaryChallenge
