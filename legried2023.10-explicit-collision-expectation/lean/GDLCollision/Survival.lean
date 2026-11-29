module

public import GDLCollision.CountCoefficients

@[expose] public section

open scoped BigOperators
namespace GDLCollision

noncomputable def survivingMass (a p q c : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, (1-a)*a^n*(1-c^(n+1))*familyMass p q (n+1) s

noncomputable def leafWeight (rA rB : ℝ) (s : ℕ) : ℝ := (1-rA^s)*(1-rB^s)

noncomputable def survivalDenominator (a p q c rA rB : ℝ) : ℝ :=
  ∑' m : ℕ, leafWeight rA rB (m+1)*survivingMass a p q c (m+1)

noncomputable def survivalNumerator (a p q c rA rB : ℝ) : ℝ :=
  ∑' m : ℕ, leafWeight rA rB (m+1)*collisionMass a p q c (m+1)

noncomputable def conditionalCollision (a p q c rA rB : ℝ) : ℝ :=
  survivalNumerator a p q c rA rB / survivalDenominator a p q c rA rB

lemma survivingMass_term_nonneg {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s n : ℕ) :
    0 ≤ (1-a)*a^n*(1-c^(n+1))*familyMass p q (n+1) s := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) (pow_nonneg ha n))
    (sub_nonneg.mpr (pow_le_one₀ hc hc1))) (familyMass_nonneg hp hp1 hq hq1 (n+1) s)

lemma survivingMass_term_bound {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (s n : ℕ) :
    (1-a)*a^n*(1-c^(n+1))*familyMass p q (n+1) s ≤
      (1-a)*(a^n*familyMass p q (n+1) s) := by
  have hu : 0 ≤ (1-a)*a^n := mul_nonneg (sub_nonneg.mpr ha1.le) (pow_nonneg ha n)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hu (sub_le_self 1 (pow_nonneg hc (n+1))))
    (familyMass_nonneg hp hp1 hq hq1 (n+1) s)
  simpa only [mul_assoc] using h

lemma summable_survivingMass {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) :
    Summable (fun n : ℕ => (1-a)*a^n*(1-c^(n+1))*familyMass p q (n+1) s) := by
  exact Summable.of_nonneg_of_le
    (survivingMass_term_nonneg ha ha1 hp hp1 hq hq1 hc hc1 s)
    (survivingMass_term_bound ha ha1 hp hp1 hq hq1 hc s)
    ((summable_positiveMass ha ha1 hp hp1 hq hq1 s).mul_left (1-a))

lemma survivingMass_nonneg {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) : 0 ≤ survivingMass a p q c s := by
  exact tsum_nonneg (survivingMass_term_nonneg ha ha1 hp hp1 hq hq1 hc hc1 s)

lemma survivingMass_bound {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) :
    survivingMass a p q c s ≤ (1-a)*positiveMass a p q s := by
  unfold survivingMass positiveMass
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (survivingMass_term_bound ha ha1 hp hp1 hq hq1 hc s)
    (summable_survivingMass ha ha1 hp hp1 hq hq1 hc hc1 s)
    ((summable_positiveMass ha ha1 hp hp1 hq hq1 s).mul_left (1-a))

lemma survivingMass_eq {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) :
    survivingMass a p q c s =
      (1-a)*(positiveMass a p q s-c*positiveMass (a*c) p q s) := by
  have hac : 0 ≤ a*c := mul_nonneg ha hc
  have hac1 : a*c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right ha hc1) ha1
  have hs1 := summable_positiveMass ha ha1 hp hp1 hq hq1 s
  have hs2 := summable_positiveMass hac hac1 hp hp1 hq hq1 s
  unfold survivingMass
  have hterm : (fun n : ℕ => (1-a)*a^n*(1-c^(n+1))*familyMass p q (n+1) s) =
      (fun n : ℕ => (1-a)*((a^n*familyMass p q (n+1) s)-
        c*((a*c)^n*familyMass p q (n+1) s))) := by
    funext n
    rw [pow_succ, mul_pow]
    ring1
  rw [hterm, tsum_mul_left, Summable.tsum_sub hs1 (hs2.mul_left c), tsum_mul_left]
  rfl

lemma survivingMass_one_lower {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (1-a)*(1-c)*((1-p)*(1-q)) ≤ survivingMass a p q c 1 := by
  have h := (summable_survivingMass ha ha1 hp hp1 hq hq1 hc hc1 1).le_tsum 0
    (fun n _ => survivingMass_term_nonneg ha ha1 hp hp1 hq hq1 hc hc1 1 n)
  simpa [survivingMass, familyMass_one, offspring] using h

lemma leafWeight_bounds {rA rB : ℝ} (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) (s : ℕ) :
    0 ≤ leafWeight rA rB s ∧ leafWeight rA rB s ≤ 1 := by
  have hA0 : 0 ≤ 1-rA^s := sub_nonneg.mpr (pow_le_one₀ hA hA1)
  have hB0 : 0 ≤ 1-rB^s := sub_nonneg.mpr (pow_le_one₀ hB hB1)
  constructor
  · exact mul_nonneg hA0 hB0
  · calc
      _ ≤ 1*(1-rB^s) := mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hA s)) hB0
      _ ≤ 1 := by simpa using sub_le_self 1 (pow_nonneg hB s)

lemma survivalTerm_bounds {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) (m : ℕ) :
    0 ≤ leafWeight rA rB (m+1)*survivingMass a p q c (m+1) ∧
    leafWeight rA rB (m+1)*survivingMass a p q c (m+1) ≤
      ((1-a)*positiveTailMass a p q)*(effectiveTail a p q)^m := by
  have hl := leafWeight_bounds hA hA1 hB hB1 (m+1)
  have hm := survivingMass_nonneg ha ha1 hp hp1 hq hq1 hc hc1 (m+1)
  constructor
  · exact mul_nonneg hl.1 hm
  · calc
      _ ≤ survivingMass a p q c (m+1) := mul_le_of_le_one_left hm hl.2
      _ ≤ (1-a)*positiveMass a p q (m+1) := survivingMass_bound ha ha1 hp hp1 hq hq1 hc hc1 _
      _ = _ := by rw [positiveMass_closed ha ha1 hp hp1 hq hq1]; ring1

lemma collisionTerm_bounds {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) (m : ℕ) :
    0 ≤ leafWeight rA rB (m+1)*collisionMass a p q c (m+1) ∧
    leafWeight rA rB (m+1)*collisionMass a p q c (m+1) ≤
      ((1-a)*positiveTailMass a p q)*(effectiveTail a p q)^m := by
  have hl := leafWeight_bounds hA hA1 hB hB1 (m+1)
  have hm := collisionMass_bounds ha ha1 hp hp1 hq hq1 hc hc1 (m+1) (Nat.succ_pos m)
  constructor
  · exact mul_nonneg hl.1 hm.1
  · calc
      _ ≤ collisionMass a p q c (m+1) := mul_le_of_le_one_left hm.1 hl.2
      _ ≤ (1-a)*positiveMass a p q (m+1) := hm.2
      _ = _ := by rw [positiveMass_closed ha ha1 hp hp1 hq hq1]; ring1

lemma summable_survivalTerms {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    Summable (fun m : ℕ => leafWeight rA rB (m+1)*survivingMass a p q c (m+1)) := by
  have hb := survivalTerm_bounds ha ha1 hp hp1 hq hq1.le hc hc1 hA hA1 hB hB1
  exact Summable.of_nonneg_of_le (fun m => (hb m).1) (fun m => (hb m).2)
    ((summable_geometric_of_lt_one (effectiveTail_nonneg ha ha1 hp1 hq hq1.le)
      (effectiveTail_lt_one ha ha1 hp1 hq1)).mul_left ((1-a)*positiveTailMass a p q))

lemma summable_collisionTerms {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    Summable (fun m : ℕ => leafWeight rA rB (m+1)*collisionMass a p q c (m+1)) := by
  have hb := collisionTerm_bounds ha ha1 hp hp1 hq hq1.le hc hc1 hA hA1 hB hB1
  exact Summable.of_nonneg_of_le (fun m => (hb m).1) (fun m => (hb m).2)
    ((summable_geometric_of_lt_one (effectiveTail_nonneg ha ha1 hp1 hq hq1.le)
      (effectiveTail_lt_one ha ha1 hp1 hq1)).mul_left ((1-a)*positiveTailMass a p q))

theorem survivalDenominator_lower {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hA : 0 ≤ rA) (hA1 : rA ≤ 1)
    (hB : 0 ≤ rB) (hB1 : rB ≤ 1) :
    (1-a)*(1-p)*(1-q)*(1-c)*(1-rA)*(1-rB) ≤ survivalDenominator a p q c rA rB := by
  have hs := summable_survivalTerms ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1
  have hl := hs.le_tsum 0 (fun m _ =>
    (survivalTerm_bounds ha ha1 hp hp1 hq hq1.le hc hc1 hA hA1 hB hB1 m).1)
  have hfirst := mul_le_mul_of_nonneg_left
    (survivingMass_one_lower ha ha1 hp hp1 hq hq1.le hc hc1)
    (leafWeight_bounds hA hA1 hB hB1 1).1
  calc
    _ = leafWeight rA rB 1*((1-a)*(1-c)*((1-p)*(1-q))) := by simp [leafWeight]; ring1
    _ ≤ leafWeight rA rB 1*survivingMass a p q c 1 := hfirst
    _ ≤ _ := by simpa [survivalDenominator] using hl

theorem survivalDenominator_pos {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) :
    0 < survivalDenominator a p q c rA rB := by
  apply lt_of_lt_of_le _ (survivalDenominator_lower ha ha1 hp hp1.le hq hq1 hc hc1.le hA hA1.le hB hB1.le)
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hp1))
    (sub_pos.mpr hq1)) (sub_pos.mpr hc1)) (sub_pos.mpr hA1)) (sub_pos.mpr hB1)

lemma collisionMass_le_survivingMass {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) (hs : 0 < s) :
    collisionMass a p q c s ≤ survivingMass a p q c s := by
  have hw : ∀ n : ℕ, 0 ≤ (1-a)*a^n*(1-c^(n+1)) := by
    intro n
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) (pow_nonneg ha n))
      (sub_nonneg.mpr (pow_le_one₀ hc hc1))
  have hnon : ∀ n : ℕ, 0 ≤ (1-a)*a^n*(1-c^(n+1))*familyMoment p q (n+1) s := by
    intro n
    exact mul_nonneg (hw n) (familyMoment_nonneg hp hp1 hq hq1 (n+1) s)
  have hb : ∀ n : ℕ,
      (1-a)*a^n*(1-c^(n+1))*familyMoment p q (n+1) s ≤
      (s:ℝ)^2*((1-a)*a^n*(1-c^(n+1))*familyMass p q (n+1) s) := by
    intro n
    have h := mul_le_mul_of_nonneg_left (familyMoment_bound hp hp1 hq hq1 (n+1) s) (hw n)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hsg := (summable_survivingMass ha ha1 hp hp1 hq hq1 hc hc1 s).mul_left ((s:ℝ)^2)
  have hsf := Summable.of_nonneg_of_le hnon hb hsg
  have hsum := Summable.tsum_le_tsum hb hsf hsg
  rw [tsum_mul_left] at hsum
  have hpos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  simpa only [survivingMoment, survivingMass, mul_comm] using hsum

theorem conditionalCollision_bounds {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) :
    0 ≤ conditionalCollision a p q c rA rB ∧ conditionalCollision a p q c rA rB ≤ 1 := by
  have hZ := survivalDenominator_pos ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1
  have hN0 : 0 ≤ survivalNumerator a p q c rA rB := by
    exact tsum_nonneg (fun m =>
      (collisionTerm_bounds ha ha1 hp hp1.le hq hq1.le hc hc1.le hA hA1.le hB hB1.le m).1)
  have hNZ : survivalNumerator a p q c rA rB ≤ survivalDenominator a p q c rA rB := by
    apply Summable.tsum_le_tsum
    · intro m
      exact mul_le_mul_of_nonneg_left
        (collisionMass_le_survivingMass ha ha1 hp hp1.le hq hq1.le hc hc1.le (m+1) (Nat.succ_pos m))
        (leafWeight_bounds hA hA1.le hB hB1.le (m+1)).1
    · exact summable_collisionTerms ha ha1 hp hp1.le hq hq1 hc hc1.le hA hA1.le hB hB1.le
    · exact summable_survivalTerms ha ha1 hp hp1.le hq hq1 hc hc1.le hA hA1.le hB hB1.le
  constructor
  · exact div_nonneg hN0 hZ.le
  · exact (div_le_one hZ).mpr hNZ

end GDLCollision
