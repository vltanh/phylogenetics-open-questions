import SparseCompatibility.FiniteProbability

namespace SparseCompatibility

open scoped BigOperators

variable {A I : Type*} [Fintype A] [Fintype I]

theorem block_card (l : ℕ) (b : Fin 3) : (block l b).card = l := by
  classical
  unfold block
  rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h)]
  simp

theorem missing_block_mass (p : A → ℝ) (hp : ∑ a, p a = 1)
    (l : ℕ) (b : Fin 3) (a : A) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ∀ j, z (b, j) ≠ a) =
      (1 - p a) ^ l := by
  classical
  calc
    _ = mass (iidWeight p) (fun z : Fin 3 × Fin l → A =>
        ∀ i ∈ block l b, z i ≠ a) := by
      apply mass_congr
      intro z
      simp [block]
    _ = (1 - p a) ^ (block l b).card := unequal_cylinder_mass p hp _ a
    _ = (1 - p a) ^ l := by rw [block_card]

theorem count_ge_three_of_hit_blocks (l : ℕ) (z : Fin 3 × Fin l → A) (a : A)
    (h : ∀ b : Fin 3, ∃ j : Fin l, z (b, j) = a) : 3 ≤ count z a := by
  classical
  choose f hf using h
  let g : Fin 3 → Fin 3 × Fin l := fun b => (b, f b)
  have hg : Function.Injective g := fun b c hbc => congrArg Prod.fst hbc
  have hsub : Finset.univ.image g ⊆ occurrences z a := by
    intro i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
    simp [occurrences, g, hf b]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg] at hc
  simpa [count] using hc

theorem separated_of_no_witness (l : ℕ) (good bad : Finset A)
    (z : Fin 3 × Fin l → A) (hm : ¬ missing l good z)
    (hr : ¬ repeated bad z) : separated z good bad := by
  classical
  constructor
  · intro a ha
    apply count_ge_three_of_hit_blocks l z a
    intro b
    by_contra h
    push_neg at h
    exact hm ⟨a, ha, b, h⟩
  · intro a ha
    by_contra h
    have hc : 3 ≤ (occurrences z a).card := by simpa [count] using h
    obtain ⟨S, hS, hcS⟩ := Finset.exists_subset_card_eq hc
    apply hr
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcS⟩, a, ha, ?_⟩
    intro i hi
    simpa [occurrences] using hS hi

theorem missing_mass_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good : Finset A) (x : ℝ)
    (hx1 : x ≤ 1) (hgood : ∀ a ∈ good, x ≤ p a) :
    mass (iidWeight p) (missing l good) ≤ 3 * good.card * (1 - x) ^ l := by
  classical
  let w := @iidWeight (Fin 3 × Fin l) A _ p
  have hw : ∀ z, 0 ≤ w z := iidWeight_nonneg p hp0
  calc
    mass w (missing l good) ≤ ∑ a ∈ good,
        mass w (fun z => ∃ b : Fin 3, ∀ j : Fin l, z (b, j) ≠ a) := by
      exact mass_exists_le_sum w hw good _
    _ ≤ ∑ a ∈ good, ∑ b : Fin 3,
        mass w (fun z => ∀ j : Fin l, z (b, j) ≠ a) := by
      apply Finset.sum_le_sum
      intro a _
      simpa using mass_exists_le_sum w hw (Finset.univ : Finset (Fin 3))
        (fun b z => ∀ j : Fin l, z (b, j) ≠ a)
    _ = ∑ a ∈ good, ∑ _b : Fin 3, (1 - p a) ^ l := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact missing_block_mass p hp1 l b a
    _ ≤ ∑ _a ∈ good, ∑ _b : Fin 3, (1 - x) ^ l := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro _ _
      exact pow_le_pow_left₀ (sub_nonneg.mpr (coordinate_le_one p hp0 hp1 a))
        (sub_le_sub_left (hgood a ha) 1) l
    _ = 3 * good.card * (1 - x) ^ l := by simp; ring

theorem repeated_mass_bound [DecidableEq I] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (bad : Finset A) (y : ℝ) (hy : 0 ≤ y) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (repeated (I := I) bad) ≤
      ((Fintype.card I).choose 3 : ℝ) * y ^ 2 := by
  classical
  let w := @iidWeight I A _ p
  have hw : ∀ z, 0 ≤ w z := iidWeight_nonneg p hp0
  calc
    mass w (repeated bad) ≤
        ∑ S ∈ (Finset.univ : Finset I).powersetCard 3,
          mass w (fun z => ∃ a ∈ bad, ∀ i ∈ S, z i = a) := by
      exact mass_exists_le_sum w hw _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset I).powersetCard 3,
          ∑ a ∈ bad, mass w (fun z => ∀ i ∈ S, z i = a) := by
      apply Finset.sum_le_sum
      intro S _
      exact mass_exists_le_sum w hw bad _
    _ = ∑ _S ∈ (Finset.univ : Finset I).powersetCard 3,
          ∑ a ∈ bad, (p a) ^ 3 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
      apply Finset.sum_congr rfl
      intro a _
      rw [equal_cylinder_mass p hp1 S a, hcard]
    _ ≤ ∑ _S ∈ (Finset.univ : Finset I).powersetCard 3, y ^ 2 := by
      exact Finset.sum_le_sum (fun _ _ => cubic_mass_bound p hp0 hp1 bad y hy hbad)
    _ = ((Fintype.card I).choose 3 : ℝ) * y ^ 2 := by simp

/-- The paper's finite-sample theorem. No concentration hypothesis is assumed:
the law is explicitly the iid product law on all 3*l sample coordinates. -/
theorem finite_sample_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * (1 - x) ^ l + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  classical
  let w := @iidWeight (Fin 3 × Fin l) A _ p
  have hw : ∀ z, 0 ≤ w z := iidWeight_nonneg p hp0
  calc
    mass w (fun z => ¬ separated z good bad) ≤
        mass w (fun z => missing l good z ∨ repeated bad z) := by
      apply mass_mono w hw
      intro z hz
      by_contra hn
      push_neg at hn
      exact hz (separated_of_no_witness l good bad z hn.1 hn.2)
    _ ≤ mass w (missing l good) + mass w (repeated bad) := mass_or_le w hw _ _
    _ ≤ 3 * good.card * (1 - x) ^ l + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
      apply add_le_add
      · exact missing_mass_bound p hp0 hp1 l good x hx1 hgood
      · simpa using repeated_mass_bound (I := Fin 3 × Fin l) p hp0 hp1 bad y hy hbad

theorem finite_sample_bound_exp (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (l : ℕ) (good bad : Finset A) (x y : ℝ)
    (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hgood : ∀ a ∈ good, x ≤ p a) (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 * good.card * Real.exp (-x * l) + ((3 * l).choose 3 : ℝ) * y ^ 2 := by
  apply (finite_sample_bound p hp0 hp1 l good bad x y hx1 hy hgood hbad).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbase : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hx1) hbase l
  simpa only [Real.exp_mul_natCast] using hpow

/-- Explicit all-n bound underlying the n log n rate. The hypotheses are the
actual categorical masses; the CFN specialization uses cited Steel bounds. -/
theorem sparse_sample_bound (p : A → ℝ) (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) (n l : ℕ) (hn : 0 < n)
    (good bad : Finset A) (hcard : good.card ≤ n) (a b : ℝ)
    (ha0 : 0 ≤ a) (han : a ≤ n) (hb : 0 ≤ b)
    (hgood : ∀ s ∈ good, a / n ≤ p s)
    (hbad : ∀ s ∈ bad, p s ≤ b / (n : ℝ) ^ 2)
    (hl : 3 * n * Real.log n ≤ (l : ℝ) * a) :
    mass (iidWeight p) (fun z : Fin 3 × Fin l → A => ¬ separated z good bad) ≤
      3 / (n : ℝ) ^ 2 + ((3 * l).choose 3 : ℝ) * (b / (n : ℝ) ^ 2) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : a / n ≤ 1 := (div_le_one hnR).mpr han
  have hy : 0 ≤ b / (n : ℝ) ^ 2 := div_nonneg hb (sq_nonneg _)
  apply (finite_sample_bound_exp p hp0 hp1 l good bad (a / n)
    (b / (n : ℝ) ^ 2) hx hy hgood hbad).trans
  apply add_le_add_left
  have hlength : 3 * Real.log n ≤ (a / n) * l := by
    calc
      3 * Real.log n = (3 * n * Real.log n) / n := by field_simp [hnR.ne'] <;> ring
      _ ≤ ((l : ℝ) * a) / n := div_le_div_of_nonneg_right hl hnR.le
      _ = (a / n) * l := by ring
  have he : Real.exp (-(a / n) * l) ≤ Real.exp (-(3 * Real.log n)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have heq : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg]
    have hinner : Real.exp (3 * Real.log n) = (n : ℝ) ^ 3 := by
      calc
        _ = (Real.exp (Real.log n)) ^ 3 := by
          simpa using Real.exp_natCast_mul 3 (Real.log n)
        _ = (n : ℝ) ^ 3 := by rw [Real.exp_log hnR]
    rw [hinner, inv_eq_one_div]
  calc
    3 * good.card * Real.exp (-(a / n) * l) ≤
        3 * n * Real.exp (-(3 * Real.log n)) := by
      have hcR : (good.card : ℝ) ≤ n := by exact_mod_cast hcard
      exact mul_le_mul (by nlinarith) he (Real.exp_pos _).le (by positivity)
    _ = 3 / (n : ℝ) ^ 2 := by rw [heq]; field_simp [hnR.ne'] <;> ring
variable [DecidableEq I]

theorem count_moment (p : A → ℝ) (hp1 : ∑ a, p a = 1) (a : A) (u : ℝ) :
    ∑ z : I → A, iidWeight p z * u ^ count z a =
      (1 - (1-u)*p a) ^ Fintype.card I := by
  classical
  let f : I → A → ℝ := fun _ b => p b * (if b = a then u else 1)
  have hz (z : I → A) : iidWeight p z * u ^ count z a = ∏ i, f i (z i) := by
    unfold f
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
    simp [iidWeight, count, occurrences]
  have hs (i : I) : ∑ b, f i b = 1 - (1-u)*p a := by
    have he (b : A) : f i b = p b - (if b = a then (1-u)*p a else 0) := by
      by_cases hb : b = a
      · subst b; simp [f]; ring
      · simp [f,hb]
    simp_rw [he]
    rw [Finset.sum_sub_distrib,hp1]
    simp
  simp_rw [hz]
  rw [← Fintype.prod_sum]
  simp [hs]

theorem low_count (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (a : A) (u x : ℝ) (r : ℕ)
    (hu : 0 < u) (hu' : u ≤ 1) (hx : x ≤ p a) :
    mass (iidWeight p) (fun z : I → A => count z a ≤ r) ≤
      (1 - (1-u)*x) ^ Fintype.card I / u^r := by
  classical
  apply (le_div_iff₀ (pow_pos hu r)).mpr
  unfold mass
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ z : I → A, iidWeight p z * u ^ count z a := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hn := iidWeight_nonneg p hp0 z
      split
      next h => exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le hu' h) hn
      next => simp only [zero_mul]; exact mul_nonneg hn (pow_pos hu _).le
    _ = _ := count_moment p hp1 a u
    _ ≤ _ := by
      have hl := coordinate_le_one p hp0 hp1 a
      apply pow_le_pow_left₀
      · nlinarith [hp0 a]
      · nlinarith

theorem high_count (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (a : A) (r : ℕ) :
    mass (iidWeight p) (fun z : I → A => r ≤ count z a) ≤
      ((Fintype.card I).choose r : ℝ) * p a ^ r := by
  classical
  let w := @iidWeight I A _ p
  let H := (Finset.univ : Finset I).powersetCard r
  have hw := iidWeight_nonneg (I := I) p hp0
  calc
    _ ≤ mass w (fun z => ∃ S ∈ H, ∀ i ∈ S, z i = a) := by
      refine mass_mono w hw fun z hz => ?_
      obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq (show r ≤ (occurrences z a).card from hz)
      refine ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,?_⟩
      intro i hi
      simpa [occurrences] using hS hi
    _ ≤ ∑ S ∈ H, mass w (fun z => ∀ i ∈ S, z i = a) := mass_exists_le_sum w hw H _
    _ = ∑ _S ∈ H, p a ^ r := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [← (Finset.mem_powersetCard.mp hS).2]
      exact equal_cylinder_mass p hp1 S a
    _ = _ := by simp [H]

theorem variable_threshold (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (k r : ℕ) (good bad : Finset A) (x y u : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hy : 0 ≤ y) (hgood : ∀ a ∈ good, x ≤ p a)
    (hbad : ∀ a ∈ bad, p a ≤ y) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∃ a ∈ good, count z a ≤ r) ∨ (∃ a ∈ bad, r+1 ≤ count z a)) ≤
      good.card * ((1 - (1-u)*x) ^ k / u^r) + (k.choose (r+1) : ℝ) * y^r := by
  classical
  let w := @iidWeight (Fin k) A _ p
  have hw := iidWeight_nonneg (I := Fin k) p hp0
  apply (mass_or_le _ hw _ _).trans
  apply add_le_add
  · apply (mass_exists_le_sum w hw good (fun a z => count z a ≤ r)).trans
    calc
      _ ≤ ∑ _a ∈ good, (1 - (1-u)*x) ^ k / u^r := by
        refine Finset.sum_le_sum fun a ha => ?_
        simpa [w] using low_count (I := Fin k) p hp0 hp1 a u x r hu hu' (hgood a ha)
      _ = _ := by simp
  · apply (mass_exists_le_sum w hw bad (fun a z => r+1 ≤ count z a)).trans
    by_cases hb : bad.Nonempty
    · obtain ⟨a,ha⟩ := hb
      have hy := (hp0 a).trans (hbad a ha)
      calc
        _ ≤ ∑ b ∈ bad, (k.choose (r+1) : ℝ) * (p b * y^r) := by
          refine Finset.sum_le_sum fun b hb => ?_
          apply (high_count (I := Fin k) p hp0 hp1 b (r+1)).trans
          rw [Fintype.card_fin,pow_succ,mul_comm (p b ^ r)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hp0 b) (hbad b hb) r) (hp0 b)) (by positivity)
        _ ≤ _ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          have ht : ∑ b ∈ bad, p b ≤ 1 := by
            rw [← hp1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hp0 b)
          gcongr
          exact mul_le_of_le_one_left (by positivity) ht
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
      positivity


theorem distinct_misses (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (k : ℕ) (a b : A) (hne : a ≠ b) :
    mass (iidWeight p) (fun z : Fin k → A => ∀ i, z i ≠ a ∧ z i ≠ b) ≤
      (1 - p a)^k * (1 - p b)^k := by
  classical
  let f (c : A) := if c ≠ a ∧ c ≠ b then p c else 0
  have h0 : 0 ≤ ∑ c, f c := Finset.sum_nonneg fun c _ => by
    unfold f
    split <;> simp [hp0]
  have h : ∑ c, f c = 1 - p a - p b := by
    have he (c : A) : f c = p c - (if c = a then p a else 0) -
        (if c = b then p b else 0) := by
      by_cases ha : c = a
      · subst c; simp [f,hne]
      by_cases hb : c = b
      · subst c; simp [f,hne.symm]
      simp [f,ha,hb]
    simp_rw [he]
    simp [Finset.sum_sub_distrib,hp1]
  have ht : mass (iidWeight p) (fun z : Fin k → A => ∀ i, z i ≠ a ∧ z i ≠ b) =
      (∑ c, f c)^k := by
    have hC := cylinder_mass p hp1 (Finset.univ : Finset (Fin k)) (fun c => c ≠ a ∧ c ≠ b)
    simp only [Finset.mem_univ, forall_const, Finset.card_univ, Fintype.card_fin] at hC
    rw [hC]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ≠ a ∧ c ≠ b <;> simp [f,hc]
  rw [ht,← mul_pow]
  exact pow_le_pow_left₀ h0 (by nlinarith [mul_nonneg (hp0 a) (hp0 b)]) _

theorem missing_second_moment (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (k : ℕ) (G : Finset A) :
    (∑ a ∈ G, (1-p a)^k) ≤
    mass (iidWeight p) (fun z : Fin k → A => ∃ a ∈ G, ∀ i, z i ≠ a) *
      (1 + ∑ a ∈ G, (1-p a)^k) := by
  classical
  let w := @iidWeight (Fin k) A _ p
  have hw := iidWeight_nonneg (I := Fin k) p hp0
  let M (a : A) (z : Fin k → A) : ℝ := if ∀ i, z i ≠ a then 1 else 0
  let q (a : A) := (1 - p a)^k
  let m := ∑ a ∈ G, q a
  let N (z : Fin k → A) := ∑ a ∈ G, M a z
  have hm : 0 ≤ m := Finset.sum_nonneg fun a _ =>
    pow_nonneg (sub_nonneg.mpr (coordinate_le_one p hp0 hp1 a)) _
  have he (a : A) : ∑ z, w z * M a z = q a := by
    have h := unequal_cylinder_mass p hp1 (Finset.univ : Finset (Fin k)) a
    simpa [w,M,q,mass,mul_ite] using h
  have he1 : ∑ z, w z * N z = m := by
    unfold N
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => he a)
  have hp (a b : A) : ∑ z, w z * (M a z * M b z) ≤
      q a * q b + (if b = a then q a else 0) := by
    by_cases hab : b = a
    · subst b
      have hs (z : Fin k → A) : M a z * M a z = M a z := by unfold M; split <;> norm_num
      simp_rw [hs]
      simp only [he,ite_true]
      nlinarith [sq_nonneg (q a)]
    · rw [ite_eq_right hab,add_zero]
      apply le_trans _ (distinct_misses p hp0 hp1 k a b (Ne.symm hab))
      unfold mass
      apply Finset.sum_le_sum
      intro z _
      by_cases ha : ∀ i, z i ≠ a
      · by_cases hb : ∀ i, z i ≠ b
        · simp [M,ha,hb,w]
        · simp [M,hb]; split <;> simp [hw]
      · simp [M,ha]; split <;> simp [hw]
  have he2 : ∑ z, w z * N z ^ 2 ≤ m*m + m := by
    calc
      _ = ∑ a ∈ G, ∑ b ∈ G, ∑ z, w z * (M a z * M b z) := by
        simp_rw [Finset.sum_comm (s := G) (t := Finset.univ)]
        simp [N, sq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ a ∈ G, ∑ b ∈ G, (q a * q b + (if b = a then q a else 0)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hp a b
      _ = m*m + m := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hi (a : A) (ha : a ∈ G) : (∑ b ∈ G, if b = a then q a else 0) = q a := by simp [ha]
        rw [Finset.sum_congr rfl hi, ← Finset.sum_mul]
  let E (z : Fin k → A) := ∃ a ∈ G, ∀ i, z i ≠ a
  have h3 : 2*(1+m)*(∑ z, w z * N z) ≤
      (∑ z, w z * N z ^ 2) + (1+m)^2 * mass w E := by
    unfold mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    split
    · nlinarith [mul_nonneg (hw z) (sq_nonneg (N z - (1+m)))]
    next hn =>
      have hz : N z = 0 := Finset.sum_eq_zero fun a ha =>
        ite_eq_right (fun h => hn ⟨a,ha,h⟩)
      simp [hz]
  rw [he1] at h3
  change m ≤ mass w E * (1+m)
  apply le_of_mul_le_mul_left _ (show 0 < 1+m by linarith)
  linarith


/-- A site contributes one unit to either exclusive split set, or to neither. -/
theorem competitor_bound (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) [DecidableEq A] (G B : Finset A) (hd : Disjoint G B)
    (k : ℕ) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∑ i, if z i ∈ G then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B then 1 else 0 : ℕ)) ≤
      (1 + (u - 1)*(∑ a ∈ G, p a) + (u⁻¹ - 1)*(∑ a ∈ B, p a))^k := by
  classical
  let h (a : A) := u^(if a ∈ G then 1 else 0 : ℕ) / u^(if a ∈ B then 1 else 0 : ℕ)
  let f : Fin k → A → ℝ := fun _ a => p a * h a
  have hsingle (i : Fin k) (a : A) : f i a =
      p a + (u-1)*(if a ∈ G then p a else 0) + (u⁻¹-1)*(if a ∈ B then p a else 0) := by
    by_cases ha : a ∈ G
    · have hb := Finset.disjoint_left.mp hd ha
      simp [f,h,ha,hb]
      ring
    · by_cases hb : a ∈ B
      · simp [f,h,ha,hb]; ring
      · simp [f,h,ha,hb]
  have hs (i : Fin k) : ∑ a, f i a =
      1 + (u - 1)*(∑ a ∈ G, p a) + (u⁻¹ - 1)*(∑ a ∈ B, p a) := by
    simp_rw [hsingle]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, -Finset.sum_filter, hp1]
  trans ∑ z : Fin k → A, ∏ i, f i (z i)
  · unfold mass
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [f,h,Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
    have hn := iidWeight_nonneg p hp0 z
    split
    next hz =>
      exact le_mul_of_one_le_right hn ((one_le_div (pow_pos hu _)).mpr
        (pow_le_pow_of_le_one hu.le hu' hz))
    next => exact mul_nonneg hn (div_nonneg (pow_pos hu _).le (pow_pos hu _).le)
  · rw [← Fintype.prod_sum]
    simp [hs]


theorem optimal_competitor (p : A → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) [DecidableEq A] (G B : Finset A) (hd : Disjoint G B)
    (k : ℕ) (hg : (∑ a ∈ B, p a) < ∑ a ∈ G, p a) :
    mass (iidWeight p) (fun z : Fin k → A =>
      (∑ i, if z i ∈ G then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B then 1 else 0 : ℕ)) ≤
      (1 - (Real.sqrt (∑ a ∈ G, p a) - Real.sqrt (∑ a ∈ B, p a))^2)^k := by
  let g := ∑ a ∈ G, p a
  let b := ∑ a ∈ B, p a
  have hb : 0 ≤ b := Finset.sum_nonneg fun a _ => hp0 a
  have hgp : 0 < g := lt_of_le_of_lt hb hg
  have H := competitor_bound p hp0 hp1 G B hd k
  by_cases h : b = 0
  · have he : (1 - (Real.sqrt g - Real.sqrt b)^2)^k = (1 + (0 - 1)*g)^k := by
      simp [h,Real.sq_sqrt hgp.le, sub_eq_add_neg]
    change _ ≤ (1 - (Real.sqrt g - Real.sqrt b)^2)^k
    rw [he]
    have hc : Continuous (fun u : ℝ => (1 + (u - 1)*g)^k) := by fun_prop
    apply ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u hu hu'
    have hx : ∑ a ∈ B, p a = 0 := h
    simpa [g,hx] using H u hu (le_of_lt hu')
  · have hp := lt_of_le_of_ne hb (Ne.symm h)
    have hv := Real.sqrt_pos.mpr hp
    have hw := Real.sqrt_pos.mpr hgp
    let u := Real.sqrt b / Real.sqrt g
    have hu : 0 < u := div_pos hv hw
    have hu' : u ≤ 1 := (div_le_iff₀ hw).2 (by simpa using Real.sqrt_le_sqrt hg.le)
    apply (H u hu hu').trans
    have he : 1 + (u-1)*g + (u⁻¹-1)*b = 1 - (Real.sqrt g - Real.sqrt b)^2 := by
      have h1 := Real.sq_sqrt hgp.le
      have h2 := Real.sq_sqrt hb
      have h3 : u*g = Real.sqrt b * Real.sqrt g := by
        dsimp [u]
        field_simp
        nlinarith
      have h4 : u⁻¹*b = Real.sqrt b * Real.sqrt g := by
        dsimp [u]
        rw [inv_div]
        field_simp
        nlinarith
      linarith
    exact le_of_eq (congrArg (fun x => x^k) he)

theorem recovery_bound {J : Type*} [Fintype J] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) [DecidableEq A]
    (G B : J → Finset A) (hd : ∀ j, Disjoint (G j) (B j))
    (k : ℕ) (hg : ∀ j, (∑ a ∈ B j, p a) < ∑ a ∈ G j, p a) :
    mass (iidWeight p) (fun z : Fin k → A => ∃ j,
      (∑ i, if z i ∈ G j then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B j then 1 else 0 : ℕ)) ≤
      ∑ j, (1 - (Real.sqrt (∑ a ∈ G j, p a) - Real.sqrt (∑ a ∈ B j, p a))^2)^k := by
  let F (j : J) (z : Fin k → A) :=
    (∑ i, if z i ∈ G j then 1 else 0 : ℕ) ≤ (∑ i, if z i ∈ B j then 1 else 0 : ℕ)
  have hu := mass_exists_le_sum _ (iidWeight_nonneg p hp0) Finset.univ F
  simp only [Finset.mem_univ,true_and] at hu
  exact hu.trans (Finset.sum_le_sum fun j _ => optimal_competitor p hp0 hp1 (G j) (B j) (hd j) k (hg j))

omit [Fintype A] in
theorem cancel_shared [DecidableEq A] {k : ℕ} (S R : Finset A) (z : Fin k → A) :
    votes S z ≤ votes R z ↔ votes (S \ R) z ≤ votes (R \ S) z := by
  have h : votes S z + votes (R \ S) z = votes R z + votes (S \ R) z := by
    unfold votes
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hs : z i ∈ S <;> by_cases hr : z i ∈ R <;> simp [hs,hr]
  omega

theorem sample_size {J : Type*} [Fintype J] (p : A → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) [DecidableEq A]
    (S : Finset A) (R : J → Finset A) (k : ℕ) (c δ : ℝ)
    (hc : 0 < c) (hc' : c < 1) (hd : 0 < δ)
    (hg : ∀ j, (∑ a ∈ R j \ S, p a) < ∑ a ∈ S \ R j, p a)
    (hr : ∀ j, 1 - (Real.sqrt (∑ a ∈ S \ R j, p a) -
      Real.sqrt (∑ a ∈ R j \ S, p a))^2 ≤ c)
    (hk : Real.log (Fintype.card J / δ) / (-Real.log c) ≤ k) :
    mass (iidWeight p) (fun z : Fin k → A => ∃ j, votes S z ≤ votes (R j) z) ≤ δ := by
  have hneg := neg_pos.mpr (Real.log_neg hc hc')
  have hlog := (div_le_iff₀ hneg).mp hk
  have hb : (Fintype.card J : ℝ) * c^k ≤ δ := by
    rcases Nat.eq_zero_or_pos (Fintype.card J) with hz|hz
    · simpa [hz] using hd.le
    have hh := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity),mul_neg,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log hc] at hh
    rw [div_le_iff₀ hd, ← one_div,div_mul_eq_mul_div,one_mul,le_div_iff₀ (pow_pos hc _)] at hh
    exact hh
  have hu := recovery_bound p hp0 hp1 (fun j => S \ R j) (fun j => R j \ S)
    (fun j => by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1) k hg
  apply le_trans _ (hu.trans _)
  · exact le_of_eq (mass_congr _ (fun z => exists_congr (fun j => cancel_shared S (R j) z)))
  apply le_trans _ hb
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ ?_ (hr j) k
  have hf (T : Finset A) : Real.sqrt (∑ a ∈ T, p a) ≤ 1 := by
    have ht : ∑ a ∈ T, p a ≤ 1 := by
      rw [← hp1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hp0 a)
    simpa using Real.sqrt_le_sqrt ht
  have h1 := Real.sqrt_le_sqrt (hg j).le
  have h2 := hf (S \ R j)
  have h3 := Real.sqrt_nonneg (∑ a ∈ R j \ S, p a)
  nlinarith

end SparseCompatibility
