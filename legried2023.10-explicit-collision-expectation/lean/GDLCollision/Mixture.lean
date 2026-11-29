module

public import GDLCollision.Counts
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open scoped BigOperators
namespace GDLCollision

/-- Geometric mixture over the number of initial lineages, including `n=0`. -/
noncomputable def mixtureMass (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMass p q n s

/-- Geometric mixture of squared-family-size marked probabilities. -/
noncomputable def mixtureMoment (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMoment p q n s

lemma summable_mass {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    Summable (fun n : ℕ => a^n * familyMass p q n s) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg ha n) (familyMass_nonneg hp hp1 hq hq1 n s))
    (fun n => mul_le_of_le_one_right (pow_nonneg ha n) (familyMass_le_one hp hp1 hq hq1 n s))
    (summable_geometric_of_lt_one ha ha1)

lemma summable_moment {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    Summable (fun n : ℕ => a^n * familyMoment p q n s) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg ha n) (familyMoment_nonneg hp hp1 hq hq1 n s))
    (fun n => ?_)
    ((summable_geometric_of_lt_one ha ha1).mul_right ((s:ℝ)^2))
  exact mul_le_mul_of_nonneg_left
    (le_trans (familyMoment_bound hp hp1 hq hq1 n s)
      (mul_le_of_le_one_right (sq_nonneg _) (familyMass_le_one hp hp1 hq hq1 n s)))
    (pow_nonneg ha n)

lemma mixtureMass_recurrence {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    mixtureMass a p q s = (if s = 0 then 1 else 0) +
      a * ∑ j ∈ Finset.range (s+1), offspring p q j * mixtureMass a p q (s-j) := by
  rw [mixtureMass, (summable_mass ha ha1 hp hp1 hq hq1 s).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, familyMass]
  congr 1
  have hterm : (fun n : ℕ => a^(n+1) * ∑ j ∈ Finset.range (s+1),
      offspring p q j * familyMass p q n (s-j)) =
      (fun n : ℕ => ∑ j ∈ Finset.range (s+1), (a*offspring p q j) *
        (a^n * familyMass p q n (s-j))) := by
    funext n
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring1
  rw [hterm]
  rw [Summable.tsum_finsetSum]
  · simp_rw [tsum_mul_left]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mixtureMass]
    ring1
  · intro j hj
    exact (summable_mass ha ha1 hp hp1 hq hq1 (s-j)).mul_left (a * offspring p q j)

lemma mixtureMoment_recurrence {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    mixtureMoment a p q s = a * ∑ j ∈ Finset.range (s+1), offspring p q j *
      ((j:ℝ)^2 * mixtureMass a p q (s-j) + mixtureMoment a p q (s-j)) := by
  rw [mixtureMoment, (summable_moment ha ha1 hp hp1 hq hq1 s).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, familyMoment, zero_add]
  have hterm : (fun n : ℕ => a^(n+1) * ∑ j ∈ Finset.range (s+1),
      offspring p q j * ((j:ℝ)^2 * familyMass p q n (s-j) + familyMoment p q n (s-j))) =
      (fun n : ℕ => ∑ j ∈ Finset.range (s+1), (a*offspring p q j) *
        ((j:ℝ)^2*(a^n * familyMass p q n (s-j)) + a^n*familyMoment p q n (s-j))) := by
    funext n
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring1
  rw [hterm, Summable.tsum_finsetSum]
  · simp_rw [tsum_mul_left]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Summable.tsum_add ((summable_mass ha ha1 hp hp1 hq hq1 (s-j)).mul_left ((j:ℝ)^2))
      (summable_moment ha ha1 hp hp1 hq hq1 (s-j)), tsum_mul_left]
    rw [mixtureMass, mixtureMoment]
    ring1
  · intro j hj
    exact (((summable_mass ha ha1 hp hp1 hq hq1 (s-j)).mul_left ((j:ℝ)^2)).add
      (summable_moment ha ha1 hp hp1 hq hq1 (s-j))).mul_left (a*offspring p q j)

lemma mixtureMoment_at_zero (a p q : ℝ) : mixtureMoment a p q 0 = 0 := by
  simp [mixtureMoment, familyMoment_at_zero]

lemma mixtureMoment_bound {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    mixtureMoment a p q s ≤ (s:ℝ)^2 * mixtureMass a p q s := by
  rw [mixtureMoment, mixtureMass, ← tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    have := mul_le_mul_of_nonneg_left (familyMoment_bound hp hp1 hq hq1 n s)
      (pow_nonneg ha n)
    nlinarith
  · exact summable_moment ha ha1 hp hp1 hq hq1 s
  · exact (summable_mass ha ha1 hp hp1 hq hq1 s).mul_left ((s:ℝ)^2)

/-- A stem known to carry at least one lineage has positive geometric counts. -/
noncomputable def positiveMoment (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMoment p q (n+1) s

noncomputable def positiveMass (a p q : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, a^n * familyMass p q (n+1) s

lemma summable_positiveMass {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    Summable (fun n : ℕ => a^n * familyMass p q (n+1) s) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg ha n) (familyMass_nonneg hp hp1 hq hq1 (n+1) s))
    (fun n => mul_le_of_le_one_right (pow_nonneg ha n) (familyMass_le_one hp hp1 hq hq1 (n+1) s))
    (summable_geometric_of_lt_one ha ha1)

lemma positiveMass_nonneg {a p q : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    0 ≤ positiveMass a p q s := by
  apply tsum_nonneg
  intro n
  exact mul_nonneg (pow_nonneg ha n) (familyMass_nonneg hp hp1 hq hq1 (n+1) s)

lemma positiveMass_zero_stem (p q : ℝ) (s : ℕ) :
    positiveMass 0 p q s = offspring p q s := by
  unfold positiveMass
  rw [tsum_eq_single 0]
  · simpa using familyMass_one p q s
  · intro n hn
    simp [zero_pow hn]

lemma mixtureMass_eq_mul_positive {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    mixtureMass a p q s = (if s=0 then 1 else 0) + a * positiveMass a p q s := by
  rw [mixtureMass, (summable_mass ha ha1 hp hp1 hq hq1 s).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, familyMass]
  congr 1
  rw [positiveMass, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ, familyMass]
  ring1

lemma positiveMoment_zero_stem (p q : ℝ) (s : ℕ) :
    positiveMoment 0 p q s = (s:ℝ)^2 * offspring p q s := by
  unfold positiveMoment
  rw [tsum_eq_single 0]
  · simpa using familyMoment_one p q s
  · intro n hn
    simp [zero_pow hn]

lemma summable_positiveMoment {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    Summable (fun n : ℕ => a^n * familyMoment p q (n+1) s) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg ha n) (familyMoment_nonneg hp hp1 hq hq1 (n+1) s))
    (fun n => ?_)
    ((summable_geometric_of_lt_one ha ha1).mul_right ((s:ℝ)^2))
  exact mul_le_mul_of_nonneg_left
    (le_trans (familyMoment_bound hp hp1 hq hq1 (n+1) s)
      (mul_le_of_le_one_right (sq_nonneg _) (familyMass_le_one hp hp1 hq hq1 (n+1) s)))
    (pow_nonneg ha n)

lemma mixtureMoment_eq_mul_positive {a p q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (s : ℕ) :
    mixtureMoment a p q s = a * positiveMoment a p q s := by
  rw [mixtureMoment, (summable_moment ha ha1 hp hp1 hq hq1 s).tsum_eq_zero_add]
  simp only [familyMoment, mul_zero, zero_add]
  rw [positiveMoment, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ, familyMoment]
  ring1

/-- Marked count mass after requiring survival in the outgroup branch. -/
noncomputable def survivingMoment (a p q c : ℝ) (s : ℕ) : ℝ :=
  ∑' n : ℕ, (1-a)*a^n*(1-c^(n+1))*familyMoment p q (n+1) s

lemma survivingMoment_eq {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) :
    survivingMoment a p q c s =
      (1-a)*(positiveMoment a p q s - c*positiveMoment (a*c) p q s) := by
  have hac : 0 ≤ a*c := mul_nonneg ha hc
  have hac1 : a*c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right ha hc1) ha1
  have hs1 := summable_positiveMoment ha ha1 hp hp1 hq hq1 s
  have hs2 := summable_positiveMoment hac hac1 hp hp1 hq hq1 s
  unfold survivingMoment
  have hterm : (fun n : ℕ => (1-a)*a^n*(1-c^(n+1))*familyMoment p q (n+1) s) =
      (fun n : ℕ => (1-a)*((a^n*familyMoment p q (n+1) s) -
        c*((a*c)^n*familyMoment p q (n+1) s))) := by
    funext n
    rw [pow_succ, mul_pow]
    ring1
  rw [hterm, tsum_mul_left, Summable.tsum_sub hs1 (hs2.mul_left c), tsum_mul_left]
  rfl

lemma survivingMoment_nonneg {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) :
    0 ≤ survivingMoment a p q c s := by
  apply tsum_nonneg
  intro n
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg ha n))
      (sub_nonneg.mpr (pow_le_one₀ hc hc1)))
    (familyMoment_nonneg hp hp1 hq hq1 (n+1) s)

lemma survivingMoment_bound {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) :
    survivingMoment a p q c s ≤ (s:ℝ)^2*((1-a)*positiveMass a p q s) := by
  have hB : 0 ≤ 1-a := by linarith
  have hnon : ∀ n : ℕ, 0 ≤ (1-a)*a^n*(1-c^(n+1))*familyMoment p q (n+1) s := by
    intro n
    exact mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg ha n))
      (sub_nonneg.mpr (pow_le_one₀ hc hc1)))
      (familyMoment_nonneg hp hp1 hq hq1 (n+1) s)
  have hbound : ∀ n : ℕ,
      (1-a)*a^n*(1-c^(n+1))*familyMoment p q (n+1) s ≤
      ((1-a)*(s:ℝ)^2)*(a^n*familyMass p q (n+1) s) := by
    intro n
    have hu : 0 ≤ (1-a)*a^n := mul_nonneg hB (pow_nonneg ha n)
    calc
      _ ≤ ((1-a)*a^n)*familyMoment p q (n+1) s :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hu (by linarith [pow_nonneg hc (n+1)]))
          (familyMoment_nonneg hp hp1 hq hq1 (n+1) s)
      _ ≤ ((1-a)*a^n)*((s:ℝ)^2*familyMass p q (n+1) s) :=
        mul_le_mul_of_nonneg_left (familyMoment_bound hp hp1 hq hq1 (n+1) s) hu
      _ = _ := by ring1
  have hs := (summable_positiveMass ha ha1 hp hp1 hq hq1 s).mul_left ((1-a)*(s:ℝ)^2)
  have hsf := Summable.of_nonneg_of_le hnon hbound hs
  calc
    _ ≤ ∑' n : ℕ, ((1-a)*(s:ℝ)^2)*(a^n*familyMass p q (n+1) s) :=
      Summable.tsum_le_tsum hbound hsf hs
    _ = _ := by rw [tsum_mul_left, positiveMass]; ring1

/-- Collision numerator at a fixed positive total number of descendants. -/
noncomputable def collisionMass (a p q c : ℝ) (s : ℕ) : ℝ :=
  survivingMoment a p q c s / (s:ℝ)^2

lemma collisionMass_bounds {a p q c : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (s : ℕ) (hs : 0 < s) :
    0 ≤ collisionMass a p q c s ∧
      collisionMass a p q c s ≤ (1-a)*positiveMass a p q s := by
  have hs0 : (0:ℝ) < s := by exact Nat.cast_pos.mpr hs
  constructor
  · exact div_nonneg (survivingMoment_nonneg ha ha1 hp hp1 hq hq1 hc hc1 s) (sq_nonneg _)
  · unfold collisionMass
    apply (div_le_iff₀ (sq_pos_of_pos hs0)).mpr
    simpa [mul_comm] using survivingMoment_bound ha ha1 hp hp1 hq hq1 hc hc1 s

end GDLCollision
