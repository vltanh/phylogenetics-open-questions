module
public import RatioObstruction.Defs

public section
namespace RatioObstruction
set_option maxRecDepth 20000
set_option maxHeartbeats 0

lemma cross_nonneg (a b : Bool) : 0 ≤ cross a b := by
  simp only [cross]; split_ifs <;> norm_num

lemma good4_nonneg (a b c d : Bool) : 0 ≤ good4 a b c d := by
  exact add_nonneg (add_nonneg (add_nonneg (cross_nonneg a c)
    (cross_nonneg a d)) (cross_nonneg b c)) (cross_nonneg b d)

lemma bad4_nonneg (a b c d : Bool) : 0 ≤ bad4 a b c d := by
  exact add_nonneg (cross_nonneg a b) (cross_nonneg c d)

lemma cross_compl (a b : Bool) : cross (!a) (!b) = cross a b := by
  cases a <;> cases b <;> norm_num [cross]

lemma good4_compl (a b c d : Bool) :
    good4 (!a) (!b) (!c) (!d) = good4 a b c d := by simp [good4,cross_compl]

lemma bad4_compl (a b c d : Bool) :
    bad4 (!a) (!b) (!c) (!d) = bad4 a b c d := by simp [bad4,cross_compl]

/-- The complete 64-cut polynomial certificate, including the two trivial cuts. -/
theorem seed_deficit_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hH : 0 ≤ 4*p^2-p*q-2*q^2) (c : Fin 6 → Bool) :
    0 ≤ seedDeficit p q c := by
  have hpq : 0 < p*q := mul_pos hp hq
  have hq2 : 0 < q^2 := sq_pos_of_pos hq
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
    cases h3 : c 3 <;> cases h4 : c 4 <;> cases h5 : c 5 <;>
    simp [seedDeficit,seedGood,seedBad,good4,bad4,cross,h0,h1,h2,h3,h4,h5] <;>
    nlinarith

/-- Under the strict threshold, exactly the four two-block constant cuts have zero deficit. -/
theorem seed_deficit_zero (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hH : 0 < 4*p^2-p*q-2*q^2) (c : Fin 6 → Bool) :
    seedDeficit p q c = 0 ↔ CoreSpecial c := by
  have hpq : 0 < p*q := mul_pos hp hq
  have hq2 : 0 < q^2 := sq_pos_of_pos hq
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
    cases h3 : c 3 <;> cases h4 : c 4 <;> cases h5 : c 5 <;>
    simp [seedDeficit,seedGood,seedBad,good4,bad4,cross,CoreSpecial,h0,h1,h2,h3,h4,h5] <;>
    nlinarith

lemma seed_target_values (p q : ℝ) :
    seedGood p q seedTarget = 8*p+2*q ∧ seedBad p q seedTarget = 2*q := by
  constructor <;> norm_num [seedGood,seedBad,seedTarget,good4,bad4,cross] <;> ring

lemma seed_rival_values (p q : ℝ) :
    seedGood p q seedRival = 4*p+4*q ∧ seedBad p q seedRival = 2*p := by
  constructor <;> norm_num [seedGood,seedBad,seedRival,good4,bad4,cross] <;> ring

/-- The distinct true split witnesses necessity of the threshold. -/
theorem sharp_threshold (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    seedGood p q seedRival / seedBad p q seedRival ≤
      seedGood p q seedTarget / seedBad p q seedTarget ↔
      0 ≤ 4*p^2-p*q-2*q^2 := by
  rw [(seed_rival_values p q).1,(seed_rival_values p q).2,
      (seed_target_values p q).1,(seed_target_values p q).2]
  rw [div_le_div_iff₀ (by positivity : 0 < 2*p) (by positivity : 0 < 2*q)]
  constructor <;> intro h <;> nlinarith

end RatioObstruction
