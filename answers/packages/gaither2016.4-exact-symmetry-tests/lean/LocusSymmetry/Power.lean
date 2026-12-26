import LocusSymmetry.ExactTest

noncomputable section
open scoped Classical
open scoped BigOperators
namespace LocusSymmetry

theorem signValue_sq (b : Bool) : (signValue b : ℝ) ^ 2 = 1 := by
  cases b <;> norm_num [signValue]

/-- The product measure over all signs has zero off-diagonal second moments. -/
theorem sign_pair_sum {I : Type*} [Fintype I] (i j : I) :
    (∑ s : Signs I, (signValue (s i) : ℝ) * (signValue (s j) : ℝ)) =
      if i = j then (Fintype.card (Signs I) : ℝ) else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl, if_true, ← pow_two, signValue_sq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  · let f (l : I) (b : Bool) : ℝ :=
      (if l = i then (signValue b : ℝ) else 1) *
        (if l = j then (signValue b : ℝ) else 1)
    have hp (s : Signs I) :
        (∏ l, f l (s l)) = (signValue (s i) : ℝ) * (signValue (s j) : ℝ) := by
      dsimp [f]
      rw [Finset.prod_mul_distrib]
      simp
    rw [if_neg hij]
    calc
      _ = ∑ s : Signs I, ∏ l, f l (s l) := by simp_rw [hp]
      _ = ∏ l, ∑ b : Bool, f l b := (Fintype.prod_sum f).symm
      _ = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [f, hij, Fintype.sum_bool, signValue]

theorem signed_second_moment {I : Type*} [Fintype I] (a : I → ℝ) :
    (∑ s : Signs I, (∑ i, (signValue (s i) : ℝ) * a i) ^ 2) =
      (Fintype.card (Signs I) : ℝ) * ∑ i, (a i) ^ 2 := by
  classical
  have expand (s : Signs I) :
      (∑ i, (signValue (s i) : ℝ) * a i) ^ 2 =
        ∑ i, ∑ j, ((signValue (s i) : ℝ) * (signValue (s j) : ℝ)) * (a i * a j) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [expand]
  calc
    _ = ∑ i, ∑ j, ∑ s : Signs I,
        ((signValue (s i) : ℝ) * (signValue (s j) : ℝ)) * (a i * a j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, (if i = j then (Fintype.card (Signs I) : ℝ) else 0) *
        (a i * a j) := by simp_rw [← Finset.sum_mul, sign_pair_sum]
    _ = _ := by simp [Finset.mul_sum, pow_two]

theorem signed_score_second_moment_bound {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) :
    (∑ s : Signs I, (realSignedScore c s) ^ 2) ≤
      (Fintype.card J : ℝ) * (Fintype.card (Signs I) : ℝ) * matrixEnergy c := by
  have point (s : Signs I) : (realSignedScore c s) ^ 2 ≤
      (Fintype.card J : ℝ) * ∑ j, (∑ i, (signValue (s i) : ℝ) * c i j) ^ 2 := by
    simpa [realSignedScore, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j => |∑ i, (signValue (s i) : ℝ) * c i j|))
  calc
    _ ≤ ∑ s : Signs I, (Fintype.card J : ℝ) *
        ∑ j, (∑ i, (signValue (s i) : ℝ) * c i j) ^ 2 :=
      Finset.sum_le_sum (fun s hs => point s)
    _ = (Fintype.card J : ℝ) *
        ∑ j, ∑ s : Signs I, (∑ i, (signValue (s i) : ℝ) * c i j) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      simp_rw [signed_second_moment, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [matrixEnergy]
      ring

/-- Deterministic upper bound for every supplied positive tail threshold. -/
theorem realSignTail_energy_bound {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (t : ℝ) (ht : 0 < t) :
    realSignTail c t ≤ (Fintype.card J : ℝ) * matrixEnergy c / t ^ 2 := by
  classical
  have hn : 0 < (Fintype.card (Signs I) : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have htail : (tailCount (realSignedScore c) t : ℝ) * t ^ 2 ≤
      ∑ s : Signs I, (realSignedScore c s) ^ 2 := by
    calc
      _ = ∑ s : Signs I, if t ≤ realSignedScore c s then t ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        simp [tailCount, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro s hs
        split_ifs with h
        · have hscore : 0 ≤ realSignedScore c s :=
            Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          nlinarith
        · exact sq_nonneg _
  unfold realSignTail
  rw [div_le_div_iff₀ hn ht2]
  have h := htail.trans (signed_score_second_moment_bound c)
  nlinarith

theorem realSignTail_le_one {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (t : ℝ) : realSignTail c t ≤ 1 := by
  have hn : 0 < (Fintype.card (Signs I) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold realSignTail
  rw [div_le_iff₀ hn, one_mul]
  exact_mod_cast Finset.card_filter_le (Finset.univ : Finset (Signs I))
    (fun s => t ≤ realSignedScore c s)

/-- The energy certificate dominates the exact observed-score p-value. -/
theorem realSignTail_le_certificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : realSignTail c (matrixScore c) ≤ energyCertificate c := by
  unfold energyCertificate
  split_ifs with h
  · exact realSignTail_le_one c _
  · apply le_min (realSignTail_le_one c _)
    apply realSignTail_energy_bound
    have hz : 0 ≤ matrixScore c := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    exact lt_of_le_of_ne hz (Ne.symm h)

theorem sum_restrict_of_zero {J : Type*} [Fintype J]
    (s : Finset J) (f : J → ℝ) (hz : ∀ j, j ∉ s → f j = 0) :
    (∑ j, f j) = ∑ j : s, f j := by
  rw [Finset.sum_coe_sort]
  symm
  exact Finset.sum_subset (Finset.subset_univ s) (fun j hj hjs => hz j hjs)

/-- Discarding columns that vanish in every locus preserves every randomized score. -/
theorem realSignedScore_restrict {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0)
    (eps : Signs I) :
    realSignedScore c eps = realSignedScore (fun i (j : s) => c i j) eps := by
  apply sum_restrict_of_zero s (fun j => |∑ i, (signValue (eps i) : ℝ) * c i j|)
  intro j hj
  have hh (i : I) : c i j = 0 := hz i j hj
  simp [hh]

theorem matrixEnergy_restrict {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0) :
    matrixEnergy c = matrixEnergy (fun i (j : s) => c i j) := by
  apply Finset.sum_congr rfl
  intro i hi
  apply sum_restrict_of_zero s (fun j => (c i j) ^ 2)
  intro j hj
  simp [hz i j hj]

theorem realSignTail_restrict {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0) (t : ℝ) :
    realSignTail c t = realSignTail (fun i (j : s) => c i j) t := by
  unfold realSignTail tailCount
  simp_rw [realSignedScore_restrict c s hz]

theorem realSignTail_support_bound {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (s : Finset J) (hz : ∀ i j, j ∉ s → c i j = 0)
    (t : ℝ) (ht : 0 < t) :
    realSignTail c t ≤ (s.card : ℝ) * matrixEnergy c / t ^ 2 := by
  rw [realSignTail_restrict c s hz]
  have h := realSignTail_energy_bound (fun i (j : s) => c i j) t ht
  simpa only [Fintype.card_coe, ← matrixEnergy_restrict c s hz] using h

theorem realSignTail_le_activeCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : realSignTail c (matrixScore c) ≤ activeCertificate c := by
  unfold activeCertificate
  split_ifs with h
  · exact realSignTail_le_one c _
  · apply le_min (realSignTail_le_one c _)
    have hz : ∀ i j, j ∉ activeCoordinates c → c i j = 0 := by
      intro i j hj
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hne⟩⟩)
    have hs : 0 < matrixScore c :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Ne.symm h)
    exact realSignTail_support_bound c (activeCoordinates c) hz _ hs

theorem activeCertificate_le_energyCertificate {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) : activeCertificate c ≤ energyCertificate c := by
  unfold activeCertificate energyCertificate
  split_ifs with h
  · exact le_rfl
  · apply min_le_min_left 1
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast Finset.card_le_univ (activeCoordinates c)
    · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem realSignedScore_cast {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℤ) (s : Signs I) :
    realSignedScore (fun i j => (c i j : ℝ)) s = (signedScore c s : ℝ) := by
  simp [realSignedScore, signedScore, Int.cast_sum, Int.cast_abs, Int.cast_mul]

theorem orbitP_eq_realSignTail {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) :
    orbitP x = realSignTail (fun i q => (locusContrast (x i) q : ℝ))
      (matrixScore (fun i q => (locusContrast (x i) q : ℝ))) := by
  have score (s : Signs L) :
      realSignedScore (fun i q => (locusContrast (x i) q : ℝ)) s =
        (rawScore (flipData s x) : ℝ) := by
    rw [realSignedScore_cast, rawScore_action]
  have obs : matrixScore (fun i q => (locusContrast (x i) q : ℝ)) =
      (rawScore x : ℝ) := by simpa [matrixScore] using score (fun _ => false)
  simp [orbitP, realSignTail, tailCount, score, obs]

theorem orbitP_le_alignmentCertificate {k : ℕ} {L : Type*} [Fintype L]
    {lengths : L → ℕ} (x : Data k L lengths) : orbitP x ≤ alignmentCertificate x := by
  rw [orbitP_eq_realSignTail]
  exact realSignTail_le_activeCertificate _

theorem rejectionMass_antitone {A : Type*} [Fintype A] (w p q : A → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hpq : ∀ x, p x ≤ q x) (alpha : ℝ) :
    rejectionMass w q alpha ≤ rejectionMass w p alpha := by
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hw x)
  by_cases hq : q x ≤ alpha
  · have hp : p x ≤ alpha := (hpq x).trans hq
    simp [hq, hp]
  · simp only [if_neg hq]
    split_ifs <;> norm_num

/-- The polynomial-time certificate inherits the exact finite alignment calibration. -/
theorem alignmentCertificate_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : Data k L lengths → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (winv : ∀ s x, w (flipData s x) = w x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass w alignmentCertificate alpha ≤ alpha := by
  calc
    _ ≤ rejectionMass w orbitP alpha :=
      rejectionMass_antitone w orbitP alignmentCertificate wnonneg
        orbitP_le_alignmentCertificate alpha
    _ ≤ alpha := invariant_law_size w wnonneg wnorm winv alpha ha

/-- A finite signal/energy certificate: no limiting probability assumption is hidden. -/
theorem energyCertificate_rejects_of_signal {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (a b alpha : ℝ)
    (ha : 0 < a) (hb : matrixEnergy c ≤ b)
    (hsignal : a ≤ matrixScore c)
    (hthreshold : (Fintype.card J : ℝ) * b ≤ alpha * a ^ 2)
    (halpha : 0 ≤ alpha) : energyCertificate c ≤ alpha := by
  have hs : 0 < matrixScore c := ha.trans_le hsignal
  have hn : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card J : ℝ) * matrixEnergy c ≤ alpha * (matrixScore c) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hb hn
    have h2 : a ^ 2 ≤ (matrixScore c) ^ 2 := by nlinarith
    exact h1.trans (hthreshold.trans (mul_le_mul_of_nonneg_left h2 halpha))
  unfold energyCertificate
  rw [if_neg (ne_of_gt hs)]
  exact (min_le_right _ _).trans ((div_le_iff₀ (sq_pos_of_pos hs)).mpr he)

/-- A finite probability power bound derived from a centered second-moment budget.
The centering vector may, in particular, be the mean of the summed contrasts. -/
theorem certificate_power_from_centered_budget {A I J : Type*}
    [Fintype A] [Fintype I] [Fintype J]
    (w : A → ℝ) (c : A → I → J → ℝ) (mu : J → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (B E delta alpha : ℝ) (hdelta : 0 < delta) (halpha : 0 ≤ alpha)
    (hsignal : delta ≤ ∑ j, |mu j|)
    (henergy : ∀ x, matrixEnergy (c x) ≤ E)
    (hbudget : (∑ x, w x * ∑ j, ((∑ i, c x i j) - mu j) ^ 2) ≤ B)
    (hlevel : 4 * (Fintype.card J : ℝ) * E ≤ alpha * delta ^ 2) :
    (∑ x, w x * if alpha < energyCertificate (c x) then 1 else 0) ≤
      4 * (Fintype.card J : ℝ) * B / delta ^ 2 := by
  classical
  let d : ℝ := Fintype.card J
  let err (x : A) : ℝ := ∑ j, |(∑ i, c x i j) - mu j|
  let err2 (x : A) : ℝ := ∑ j, ((∑ i, c x i j) - mu j) ^ 2
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have herr2 (x : A) : 0 ≤ err2 x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcauchy (x : A) : (err x) ^ 2 ≤ d * err2 x := by
    simpa [err, err2, d, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j => |(∑ i, c x i j) - mu j|))
  have triangle (x : A) : (∑ j, |mu j|) ≤ matrixScore (c x) + err x := by
    have point (j : J) : |mu j| ≤ |∑ i, c x i j| + |(∑ i, c x i j) - mu j| := by
      calc
        |mu j| = |(∑ i, c x i j) + (mu j - ∑ i, c x i j)| := by congr 1; ring
        _ ≤ |∑ i, c x i j| + |mu j - ∑ i, c x i j| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j hj => point j)
    simpa [matrixScore, realSignedScore, signValue, err, Finset.sum_add_distrib] using h
  have point (x : A) :
      (if alpha < energyCertificate (c x) then (delta / 2) ^ 2 else 0) ≤ d * err2 x := by
    split_ifs with hbad
    · have hsmall : matrixScore (c x) < delta / 2 := by
        apply lt_of_not_ge
        intro hlarge
        have hreject := energyCertificate_rejects_of_signal (c x) (delta / 2) E alpha
          (by positivity) (henergy x) hlarge (by nlinarith [hlevel]) halpha
        exact (not_lt_of_ge hreject) hbad
      have herr : delta / 2 < err x := by linarith [triangle x]
      have herr0 : 0 ≤ err x := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hsquare : (delta / 2) ^ 2 ≤ (err x) ^ 2 := by nlinarith
      exact hsquare.trans (hcauchy x)
    · exact mul_nonneg hd (herr2 x)
  have hmass :
      (∑ x, w x * if alpha < energyCertificate (c x) then 1 else 0) * (delta / 2) ^ 2 ≤
        d * B := by
    calc
      _ = ∑ x, w x * if alpha < energyCertificate (c x) then (delta / 2) ^ 2 else 0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        split_ifs <;> ring
      _ ≤ ∑ x, w x * (d * err2 x) :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (point x) (wnonneg x))
      _ = d * ∑ x, w x * err2 x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ ≤ d * B := mul_le_mul_of_nonneg_left hbudget hd
  rw [le_div_iff₀ (sq_pos_of_pos hdelta)]
  dsimp [d] at hmass
  nlinarith [hmass]

end LocusSymmetry
