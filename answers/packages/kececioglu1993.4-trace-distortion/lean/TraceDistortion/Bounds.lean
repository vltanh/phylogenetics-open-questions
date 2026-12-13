module
public import TraceDistortion.Defs
public noncomputable section
namespace TraceDistortion
open scoped BigOperators

theorem threshold_count (a b : ℕ) :
    (Finset.Ico (min a b) (max a b)).card = gap a b := by
  simp [gap]

theorem shift_count (K d : ℕ) :
    ((Finset.range K).filter fun a => a+d < K).card = K-d := by
  have sets : ((Finset.range K).filter fun a => a+d < K) = Finset.range (K-d) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [sets, Finset.card_range]

theorem ordered_shift {n r m K : ℕ} (I : Instance n r m) (t : Labels n)
    (s : Fin r → Fin K) (ht : Ordered I t) : Ordered I (shifted I t s) := by
  intro u v rows before
  simpa [shifted, rows] using Nat.add_lt_add_right (ht u v rows before) (s (I.row v)).val

theorem missed_weight (a b : ℕ) (w : ℚ) (hw : 0 ≤ w) :
    w - (if a=b then w else 0) ≤ w * gap a b := by
  by_cases h : a = b
  · simp [h, gap]
  · have hg : 1 ≤ gap a b := by unfold gap; omega
    have hq : (1:ℚ) ≤ gap a b := by exact_mod_cast hg
    simpa [h] using mul_le_mul_of_nonneg_left hq hw

theorem gap_cap (a b H : ℕ) (ha : a ≤ H) (hb : b ≤ H) (w : ℚ) (hw : 0 ≤ w) :
    w * gap a b ≤ (H : ℚ) * (w - (if a=b then w else 0)) := by
  by_cases h : a = b
  · simp [h, gap]
  · have hg : gap a b ≤ H := by unfold gap; omega
    have hq : (gap a b : ℚ) ≤ H := by exact_mod_cast hg
    simpa [h, mul_comm] using mul_le_mul_of_nonneg_left hq hw

theorem positive_part (K d : ℕ) : (K:ℚ) - d ≤ ((K-d:ℕ):ℚ) := by
  by_cases h : d ≤ K
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    have hd : (K:ℚ) ≤ d := by exact_mod_cast Nat.le_of_not_ge h
    simp; linarith

/-- An actual minimum threshold cut solves the unrestricted ordered-label problem. -/
theorem cut_optimum {n r m : ℕ} (I : Instance n r m) (hn : 2 ≤ n)
    (c : Cut n) (hc : ∀ z, cutCost I c ≤ cutCost I z) :
    Ordered I (cutLabel c) ∧ cutCost I c = distortion I (cutLabel c) ∧
    (∀ t, Ordered I t → distortion I (cutLabel c) ≤ distortion I t) ∧
    total I - distortion I (cutLabel c) ≤ score I (cutLabel c) ∧
    (∀ t, Ordered I t → score I t ≤ total I - distortion I (cutLabel c) / (n-1 : ℚ)) := by
  -- Pending: finite-cut prefix bijection, compression, summation of missed_weight and gap_cap.
  sorry

theorem potential_bound {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (K : ℕ) (hK : 0 < K) :
    total I / K - distortion I t / (K:ℚ)^2 ≤ potential I t K := by
  have hk : (0:ℚ) < K := by exact_mod_cast hK
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun e _ =>
    mul_le_mul_of_nonneg_left (positive_part K (edgeGap I t e)) (I.positive e).le)
  simp_rw [mul_sub] at hs
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  unfold potential total distortion
  apply (le_div_iff₀ (sq_pos_of_pos hk)).2
  convert hs using 1 <;> field_simp <;> ring

theorem shift_rounding {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) :
    ∃ s : Fin r → Fin K, Ordered I (shifted I t s) ∧ potential I t K ≤ score I (shifted I t s) := by
  -- Pending: sum over all row offsets using shift_count, then select by conditional averaging.
  sorry

theorem finite_width {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (D : ℕ) (hD : ∀ e, edgeGap I t e ≤ D) (K : ℕ) (hK : 0 < K) :
    ∃ k, 0 < k ∧ k ≤ max 1 (2*D) ∧ potential I t K ≤ potential I t k := by
  -- Pending: compare W/K - D(t)/K² at K and at the last searched width.
  sorry

theorem mean_certificate {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) (half : 2*distortion I t ≤ total I*K) :
    ∃ s : Fin r → Fin K, total I / (2*(K:ℚ)) ≤ score I (shifted I t s) := by
  obtain ⟨s, _, hs⟩ := shift_rounding I t ht K hK
  refine ⟨s, le_trans ?_ ((potential_bound I t K hK).trans hs)⟩
  have hk : (0:ℚ) < K := by exact_mod_cast hK
  field_simp [ne_of_gt hk]; nlinarith

theorem length_certificate {n r m : ℕ} (I : Instance n r m) (L : ℕ)
    (lengths : ∀ i, lengthAt I i ≤ L) (hL : 2 ≤ L) :
    ∃ s : Fin r → Fin (2*(L-1)), Ordered I (shifted I (rank I) s) ∧
      total I / (4*((L:ℚ)-1)) ≤ score I (shifted I (rank I) s) := by
  -- Pending: rank is strictly increasing within a row; every rank is at most L-1.
  sorry

theorem single_position {n r m : ℕ} (I : Instance n r m) (h : ∀ i, lengthAt I i ≤ 1) :
    Ordered I (fun _ => 0) ∧ score I (fun _ => 0) = total I := by
  constructor
  · intro u v rows before
    have two : ({u,v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => I.row z = I.row v) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [rows]
    have hc := Finset.card_le_card two
    have ne := ne_of_lt before
    simp [ne] at hc
    have := h (I.row v)
    unfold lengthAt at this
    omega
  · simp [score, total]

theorem forest_certificate {n r m : ℕ} (I : Instance n r m) (w : Fin r × Fin r → ℚ)
    (pairwise : ∀ ij ∈ rowPairs r, pairBest I ij (w ij)) (hr : 2 ≤ r)
    (F : Finset (Fin r × Fin r)) (hf : Forest F)
    (best : ∀ G, Forest G → ∑ ij ∈ G, w ij ≤ ∑ ij ∈ F, w ij) :
    (∃ t, Ordered I t ∧ ∑ ij ∈ F, w ij ≤ score I t) ∧
    (∀ t, Ordered I t → score I t ≤ ∑ ij ∈ rowPairs r, w ij) ∧
    2 * (∑ ij ∈ rowPairs r, w ij) ≤ r * (∑ ij ∈ F, w ij) ∧
    (∀ (a : ℕ) (cover : Fin a → Finset (Fin r × Fin r)),
      (∀ j, Forest (cover j)) → (∀ ij ∈ rowPairs r, 0 < w ij → ∃ j, ij ∈ cover j) →
      ∑ ij ∈ rowPairs r, w ij ≤ a * (∑ ij ∈ F, w ij)) := by
  -- Pending: merge pairwise alignments by leaf insertion and double-count stars/forest covers.
  sorry

theorem raw_weight_barrier (L : ℕ) (hL : 0 < L) (eps : ℝ) (heps : 0 < eps) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ p : (Fin k × Fin k) → Fin L × Fin L,
      ∀ t : Fin k → Fin L → ℕ, (∀ i, StrictMono (t i)) →
        (randomInstanceHits p t : ℝ) ≤ (1/(L:ℝ)+eps) * (rowPairs k).card := by
  -- Pending: independent row-pair trials, Hoeffding, compression to k*L labels, union bound.
  sorry
end TraceDistortion
