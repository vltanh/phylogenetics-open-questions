import BinaryGap.Defs

namespace BinaryGap
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem pointwise_gap {r : ℕ} (c : ℕ) (a b : Fin r → ℕ)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) :
    soft c a b ≤ hard c a b ∧ hard c a b ≤ soft c a b + r := by
  sorry

theorem optimal_gap {r : ℕ} {X : Type*} (c : X → ℕ) (a b : X → Fin r → ℕ)
    (ha : ∀ x i, a x i ≤ 1) (hb : ∀ x i, b x i ≤ 1)
    (H S : ℕ) (hH : Optimal (fun x => hard (c x) (a x) (b x)) H)
    (hS : Optimal (fun x => soft (c x) (a x) (b x)) S) :
    S ≤ H ∧ H ≤ S + r := by
  sorry

theorem root_path (p z q : Bool) :
    1 ≤ d false p + d p z + d z q + d q true := by
  sorry

theorem rung_path (p u h v q : Bool) :
    1 ≤ d false p + d p u + d u h + d v h + d v q + d q true := by
  sorry

theorem sharp_ladder (r : ℕ) :
    Optimal (@ladderSoft r) 1 ∧ Optimal (@ladderHard r) (r+1) := by
  sorry

theorem small_certificate : ∀ (z p q u1 u2 v1 v2 h1 h2 : Bool),
    2 ≤ smallHard z p q u1 u2 v1 v2 h1 h2 ∧
    1 ≤ smallSoft z p q u1 u2 v1 v2 h1 h2 ∧
    (smallSoft z p q u1 u2 v1 v2 h1 h2 = 1 →
      smallHard z p q u1 u2 v1 v2 h1 h2 = 3) := by
  sorry

theorem small_witnesses : smallHard false false false false false false false false false = 2 ∧
    smallSoft false false true false false true true false false = 1 := by
  sorry

theorem adjusted_gap (z p q u1 u2 v1 v2 h1 h2 : Bool)
    (h : smallHard z p q u1 u2 v1 v2 h1 h2 = 2) :
    smallSoft z p q u1 u2 v1 v2 h1 h2 = 2 := by
  sorry

end BinaryGap
