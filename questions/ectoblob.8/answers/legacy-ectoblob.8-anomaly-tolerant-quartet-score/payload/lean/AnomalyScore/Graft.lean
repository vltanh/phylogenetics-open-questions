import AnomalyScore.Metric

namespace AnomalyScore

open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

attribute [local instance] Classical.propDecidable

lemma insideScore_graft (W : BridgeWeights A B) (d : A ⊕ B → A ⊕ B → ℝ)
    (a : A) (b : B) : insideScore W (graftDist d a b) = insideScore W d := by
  simp only [insideScore, topology_inside_left, topology_inside_right]

lemma leftScore_graft (W : BridgeWeights A B) (d : A ⊕ B → A ⊕ B → ℝ)
    (a : A) (b v : B) : leftScore W (graftDist d a b) v = leftScore W d b := by
  simp only [leftScore, topology_three_left]

lemma rightScore_graft (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ}
    (hd : IsTreeMetric d) (a v : A) (b : B) :
    rightScore W (graftDist d a b) v = rightScore W d a := by
  simp only [rightScore, topology_three_right hd]

lemma crossScore_graft (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ}
    (hd : IsTreeMetric d) (a : A) (b : B) :
    crossScore W (graftDist d a b) = crossMaximum W := by
  simp only [crossScore, crossMaximum, topology_two_two hd]

lemma graft_score_formula (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ}
    (hd : IsTreeMetric d) (a : A) (b : B) :
    score W (graftDist d a b) = insideScore W d +
      (Fintype.card B : ℝ) * leftScore W d b +
      (Fintype.card A : ℝ) * rightScore W d a + crossMaximum W := by
  unfold score
  rw [insideScore_graft, crossScore_graft W hd]
  simp_rw [leftScore_graft, rightScore_graft W hd]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact averaging identity.  The right-hand deficit is the sum of the
advantages of the crossing quartets after a literal tree graft. -/
theorem graft_sum_identity (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ}
    (hd : IsTreeMetric d) :
    (∑ a : A, ∑ b : B, score W (graftDist d a b)) =
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        (score W d + crossMaximum W - crossScore W d) := by
  simp_rw [graft_score_formula W hd]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold score
  ring

/-- Some actual graft achieves at least the average gain, not just a
qualitative improvement. -/
theorem exists_graft_ge_gain [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d) :
    ∃ a : A, ∃ b : B, score W d + crossMaximum W - crossScore W d ≤
      score W (graftDist d a b) := by
  classical
  by_contra h
  push_neg at h
  let a₀ : A := Classical.choice inferInstance
  let b₀ : B := Classical.choice inferInstance
  have inner (a : A) :
      (∑ b : B, score W (graftDist d a b)) <
        ∑ _b : B, (score W d + crossMaximum W - crossScore W d) := by
    exact Finset.sum_lt_sum (fun b _ => le_of_lt (h a b))
      ⟨b₀, Finset.mem_univ b₀, h a b₀⟩
  have total : (∑ a : A, ∑ b : B, score W (graftDist d a b)) <
      ∑ _a : A, ∑ _b : B, (score W d + crossMaximum W - crossScore W d) := by
    exact Finset.sum_lt_sum (fun a _ => le_of_lt (inner a))
      ⟨a₀, Finset.mem_univ a₀, inner a₀⟩
  rw [graft_sum_identity W hd] at total
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  nlinarith

lemma crossScore_lt_maximum (W : BridgeWeights A B) (hW : CrossDominant W)
    (d : A ⊕ B → A ⊕ B → ℝ) (hbad : ¬ DisplaysBridge d) :
    crossScore W d < crossMaximum W := by
  classical
  unfold DisplaysBridge at hbad
  push_neg at hbad
  obtain ⟨q₀, r₀, h₀⟩ := hbad
  have pointwise (q : Fin 2 ↪ A) (r : Fin 2 ↪ B) :
      W.cross q r (topology d (.inl (q 0)) (.inl (q 1)) (.inr (r 0)) (.inr (r 1))) ≤
        W.cross q r .first := by
    cases h : topology d (.inl (q 0)) (.inl (q 1)) (.inr (r 0)) (.inr (r 1)) with
    | first => exact le_rfl
    | second => exact le_of_lt (hW q r).1
    | third => exact le_of_lt (hW q r).2
  have witness :
      W.cross q₀ r₀
        (topology d (.inl (q₀ 0)) (.inl (q₀ 1)) (.inr (r₀ 0)) (.inr (r₀ 1))) <
        W.cross q₀ r₀ .first := by
    cases h : topology d (.inl (q₀ 0)) (.inl (q₀ 1)) (.inr (r₀ 0)) (.inr (r₀ 1)) with
    | first => exact (h₀ h).elim
    | second => exact (hW q₀ r₀).1
    | third => exact (hW q₀ r₀).2
  have inner :
      (∑ r : Fin 2 ↪ B, W.cross q₀ r
        (topology d (.inl (q₀ 0)) (.inl (q₀ 1)) (.inr (r 0)) (.inr (r 1)))) <
        ∑ r : Fin 2 ↪ B, W.cross q₀ r .first := by
    exact Finset.sum_lt_sum (fun r _ => pointwise q₀ r)
      ⟨r₀, Finset.mem_univ r₀, witness⟩
  have total :
      (∑ q : Fin 2 ↪ A, ∑ r : Fin 2 ↪ B, W.cross q r
        (topology d (.inl (q 0)) (.inl (q 1)) (.inr (r 0)) (.inr (r 1)))) <
        ∑ q : Fin 2 ↪ A, ∑ r : Fin 2 ↪ B, W.cross q r .first := by
    exact Finset.sum_lt_sum
      (fun q _ => Finset.sum_le_sum (fun r _ => pointwise q r))
      ⟨q₀, Finset.mem_univ q₀, inner⟩
  exact div_lt_div_of_pos_right total (by norm_num)

/-- Every global optimizer contains the specified bridge.  Singleton
replacement is encoded explicitly by `BridgeWeights`; crossing dominance is
the hypothesis proved for centered-square scores in `Algebra.lean`. -/
theorem optimizer_contains_bridge [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) (hW : CrossDominant W)
    {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (hmax : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e → score W e ≤ score W d) :
    DisplaysBridge d := by
  by_contra hbad
  have hgap := crossScore_lt_maximum W hW d hbad
  obtain ⟨a, b, hgain⟩ := exists_graft_ge_gain W hd
  have hupper := hmax (graftDist d a b) (graft_isTreeMetric hd a b)
  linarith

/-- A quantitative extension to an approximate optimizer of a uniformly
perturbed objective.  It needs no sign assumption on the other quartets. -/
theorem approximate_optimizer_deficit [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (empirical : (A ⊕ B → A ⊕ B → ℝ) → ℝ) (E η : ℝ)
    (herr : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      |empirical e - score W e| ≤ E)
    (hfit : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      empirical e ≤ empirical d + η) :
    crossMaximum W - crossScore W d ≤ 2 * E + η := by
  obtain ⟨a, b, hgain⟩ := exists_graft_ge_gain W hd
  have hg := graft_isTreeMetric hd a b
  have hc := abs_le.mp (herr d hd)
  have he := abs_le.mp (herr (graftDist d a b) hg)
  have hf := hfit (graftDist d a b) hg
  linarith

end AnomalyScore
