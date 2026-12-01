import BinaryGap.Defs

namespace BinaryGap
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem pointwise_gap {r : ℕ} (c : ℕ) (a b : Fin r → ℕ)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) :
    soft c a b ≤ hard c a b ∧ hard c a b ≤ soft c a b + r := by

  unfold hard soft
  have h₁ : (∑ i, min (a i) (b i)) ≤ ∑ i, (a i + b i) := by
    apply Finset.sum_le_sum
    intro i _
    exact (min_le_left _ _).trans (Nat.le_add_right _ _)
  have h₂ : (∑ i, (a i + b i)) ≤ (∑ i, min (a i) (b i)) + r := by
    calc
      _ ≤ ∑ i, (min (a i) (b i) + 1) := by
        apply Finset.sum_le_sum
        intro i _
        have h := ha i
        have h' := hb i
        by_cases hh : a i ≤ b i
        · rw [min_eq_left hh]; omega
        · rw [min_eq_right (by omega : b i ≤ a i)]; omega
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

theorem optimal_gap {r : ℕ} {X : Type*} (c : X → ℕ) (a b : X → Fin r → ℕ)
    (ha : ∀ x i, a x i ≤ 1) (hb : ∀ x i, b x i ≤ 1)
    (H S : ℕ) (hH : Optimal (fun x => hard (c x) (a x) (b x)) H)
    (hS : Optimal (fun x => soft (c x) (a x) (b x)) S) :
    S ≤ H ∧ H ≤ S + r := by

  obtain ⟨⟨x, hx⟩, hxmin⟩ := hH
  obtain ⟨⟨y, hy⟩, hymin⟩ := hS
  have h₁ := (pointwise_gap (c x) (a x) (b x) (ha x) (hb x)).1
  have h₂ := (pointwise_gap (c y) (a y) (b y) (ha y) (hb y)).2
  change soft (c y) (a y) (b y) = S at hy
  refine ⟨((hymin x).trans h₁).trans_eq hx, ?_⟩
  simpa only [hy] using (hxmin y).trans h₂

theorem root_path (p z q : Bool) :
    1 ≤ d false p + d p z + d z q + d q true := by

  cases p <;> cases z <;> cases q <;> decide

theorem rung_path (p u h v q : Bool) :
    1 ≤ d false p + d p u + d u h + d v h + d v q + d q true := by

  cases p <;> cases u <;> cases h <;> cases v <;> cases q <;> decide

theorem sharp_ladder (r : ℕ) :
    Optimal (@ladderSoft r) 1 ∧ Optimal (@ladderHard r) (r+1) := by

  constructor
  · constructor
    · refine ⟨witness r, ?_⟩
      simp [ladderSoft, soft, fixedCost, rootCost, blockCost, witness, d]
    · intro x
      have h := root_path (x.p 0) x.root (x.q 0)
      unfold ladderSoft soft fixedCost rootCost
      omega
  · constructor
    · refine ⟨witness r, ?_⟩
      simp [ladderHard, hard, fixedCost, rootCost, blockCost, witness, d, Nat.add_comm]
    · intro x
      have hroot : 1 ≤ rootCost x := root_path (x.p 0) x.root (x.q 0)
      have hsum : (∑ _i : Fin r, (1 : ℕ)) ≤
          ∑ i : Fin r, (blockCost x i + (d (x.u i) (x.h i) + d (x.v i) (x.h i))) := by
        apply Finset.sum_le_sum
        intro i _
        have hh := rung_path (x.p i.succ) (x.u i) (x.h i) (x.v i) (x.q i.succ)
        unfold blockCost
        omega
      rw [Finset.sum_add_distrib] at hsum
      simp at hsum
      simp only [ladderHard, hard, fixedCost]
      omega

theorem small_certificate : ∀ (z p q u1 u2 v1 v2 h1 h2 : Bool),
    2 ≤ smallHard z p q u1 u2 v1 v2 h1 h2 ∧
    1 ≤ smallSoft z p q u1 u2 v1 v2 h1 h2 ∧
    (smallSoft z p q u1 u2 v1 v2 h1 h2 = 1 →
      smallHard z p q u1 u2 v1 v2 h1 h2 = 3) := by

  intro z p q u1 u2 v1 v2 h1 h2
  cases z <;> cases p <;> cases q <;> cases u1 <;> cases u2 <;>
    cases v1 <;> cases v2 <;> cases h1 <;> cases h2 <;> decide

theorem small_witnesses : smallHard false false false false false false false false false = 2 ∧
    smallSoft false false true false false true true false false = 1 := by

  decide

theorem adjusted_gap (z p q u1 u2 v1 v2 h1 h2 : Bool)
    (h : smallHard z p q u1 u2 v1 v2 h1 h2 = 2) :
    smallSoft z p q u1 u2 v1 v2 h1 h2 = 2 := by

  obtain ⟨_, hs, hh⟩ := small_certificate z p q u1 u2 v1 v2 h1 h2
  have hle : smallSoft z p q u1 u2 v1 v2 h1 h2 ≤
      smallHard z p q u1 u2 v1 v2 h1 h2 := by
    unfold smallSoft smallHard
    have h₁ := min_le_left (d u1 h1) (d v1 h1)
    have h₂ := min_le_left (d u2 h2) (d v2 h2)
    omega
  by_cases he : smallSoft z p q u1 u2 v1 v2 h1 h2 = 1
  · have := hh he
    omega
  · omega

end BinaryGap
