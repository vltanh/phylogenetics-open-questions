import ConcordanceAlpha.Defs

namespace ConcordanceAlpha

lemma step_kernel_pos (s : UrnStep) (hp : 0 < s.base) {a : ℝ} (ha : 0 < a) :
    0 < s.kernel a := by
  unfold UrnStep.kernel
  positivity

lemma step_constants_pos (s : UrnStep) (hp : 0 < s.base) :
    0 < s.smallLower ∧ 0 < s.smallUpper ∧
      0 < s.largeLower ∧ 0 < s.largeUpper := by
  unfold UrnStep.smallLower UrnStep.smallUpper UrnStep.largeLower UrnStep.largeUpper
  split_ifs with h
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  · have : 0 < (s.previous : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

lemma step_small_bounds (s : UrnStep) (hp : 0 < s.base) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    s.smallLower * a ^ s.fresh ≤ s.kernel a ∧
      s.kernel a ≤ s.smallUpper * a ^ s.fresh := by
  have hd : (0 : ℝ) < (s.index + 1 : ℕ) := by positivity
  have hd2 : (0 : ℝ) < (s.index + 2 : ℕ) := by positivity
  have hden : 0 < a + (s.index + 1 : ℕ) := by positivity
  have hshift : ((s.index + 2 : ℕ) : ℝ) = (s.index + 1 : ℕ) + 1 := by norm_num <;> ring
  have hc : 0 ≤ (s.previous : ℝ) := by positivity
  by_cases hz : s.previous = 0
  · simp only [UrnStep.smallLower, UrnStep.smallUpper, UrnStep.kernel,
      UrnStep.fresh, hz, ↓reduceIte, Nat.cast_zero, add_zero, pow_one]
    constructor
    · calc
        s.base / (s.index + 2 : ℕ) * a = (a * s.base) / (s.index + 2 : ℕ) := by ring
        _ ≤ (a * s.base) / (a + (s.index + 1 : ℕ)) :=
          div_le_div_of_nonneg_left (mul_nonneg ha.le hp.le) hden (by linarith)
    · calc
        (a * s.base) / (a + (s.index + 1 : ℕ)) ≤ (a * s.base) / (s.index + 1 : ℕ) :=
          div_le_div_of_nonneg_left (mul_nonneg ha.le hp.le) hd (by linarith)
        _ = s.base / (s.index + 1 : ℕ) * a := by ring
  · simp only [UrnStep.smallLower, UrnStep.smallUpper, UrnStep.kernel,
      UrnStep.fresh, hz, ↓reduceIte, pow_zero, mul_one]
    constructor
    · calc
        (s.previous : ℝ) / (s.index + 2 : ℕ) ≤
            s.previous / (a + (s.index + 1 : ℕ)) :=
          div_le_div_of_nonneg_left hc hden (by linarith)
        _ ≤ (a * s.base + s.previous) / (a + (s.index + 1 : ℕ)) :=
          div_le_div_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg ha.le hp.le)) hden.le
    · have hap : a * s.base ≤ s.base := by
        simpa using mul_le_mul_of_nonneg_right ha1 hp.le
      calc
        (a * s.base + s.previous) / (a + (s.index + 1 : ℕ)) ≤
            (s.base + s.previous) / (a + (s.index + 1 : ℕ)) :=
          div_le_div_of_nonneg_right (add_le_add_left hap _) hden.le
        _ ≤ (s.base + s.previous) / (s.index + 1 : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) hd (by linarith)

lemma step_large_bounds (s : UrnStep) (hp : 0 < s.base) {a : ℝ}
    (ha : 1 ≤ a) : s.largeLower ≤ s.kernel a ∧ s.kernel a ≤ s.largeUpper := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hd : (0 : ℝ) < (s.index + 1 : ℕ) := by positivity
  have hd2 : (0 : ℝ) < (s.index + 2 : ℕ) := by positivity
  have hc : 0 ≤ (s.previous : ℝ) := by positivity
  have hden : 0 < a + (s.index + 1 : ℕ) := by positivity
  have hshift : ((s.index + 2 : ℕ) : ℝ) = (s.index + 1 : ℕ) + 1 := by norm_num <;> ring
  unfold UrnStep.largeLower UrnStep.largeUpper UrnStep.kernel
  constructor
  · apply (div_le_div_iff₀ hd2 hden).2
    rw [hshift]
    have h1 := mul_le_mul_of_nonneg_right ha (mul_nonneg hp.le hd.le)
    have h2 : 0 ≤ (s.previous : ℝ) * ((s.index + 1 : ℕ) + 1) := by positivity
    nlinarith
  · apply (div_le_iff₀ hden).2
    have h1 : (s.previous : ℝ) ≤ a * s.previous := by
      simpa using mul_le_mul_of_nonneg_right ha hc
    have h2 : 0 ≤ (s.base + s.previous) * (s.index + 1 : ℕ) := by positivity
    nlinarith

lemma row_kernel_pos {ss : List UrnStep} (hv : ValidRow ss) {a : ℝ} (ha : 0 < a) :
    0 < rowKernel a ss := by
  induction ss with
  | nil => simp [rowKernel]
  | cons s ss ih =>
      exact mul_pos (step_kernel_pos s (hv s (by simp)) ha)
        (ih (fun x hx => hv x (by simp [hx])))

lemma product_pos {ss : List UrnStep} {f : UrnStep → ℝ}
    (hf : ∀ s ∈ ss, 0 < f s) : 0 < product f ss := by
  induction ss with
  | nil => simp [product]
  | cons s ss ih =>
      exact mul_pos (hf s (by simp)) (ih (fun x hx => hf x (by simp [hx])))

lemma row_constants_pos {ss : List UrnStep} (hv : ValidRow ss) :
    0 < product UrnStep.smallLower ss ∧ 0 < product UrnStep.smallUpper ss ∧
      0 < product UrnStep.largeLower ss ∧ 0 < product UrnStep.largeUpper ss := by
  refine ⟨product_pos ?_, product_pos ?_, product_pos ?_, product_pos ?_⟩
  · intro s hs; exact (step_constants_pos s (hv s hs)).1
  · intro s hs; exact (step_constants_pos s (hv s hs)).2.1
  · intro s hs; exact (step_constants_pos s (hv s hs)).2.2.1
  · intro s hs; exact (step_constants_pos s (hv s hs)).2.2.2

lemma row_small_bounds {ss : List UrnStep} (hv : ValidRow ss) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    product UrnStep.smallLower ss * a ^ freshCount ss ≤ rowKernel a ss ∧
      rowKernel a ss ≤ product UrnStep.smallUpper ss * a ^ freshCount ss := by
  induction ss with
  | nil => simp [product, freshCount, rowKernel]
  | cons s ss ih =>
      have hp := hv s (by simp)
      have ht : ValidRow ss := fun x hx => hv x (by simp [hx])
      have hs := step_small_bounds s hp ha ha1
      have hh := ih ht
      have cp := step_constants_pos s hp
      have ct := row_constants_pos ht
      have hk := row_kernel_pos ht ha
      constructor
      · calc
          product UrnStep.smallLower (s :: ss) * a ^ freshCount (s :: ss) =
              (s.smallLower * a ^ s.fresh) *
                (product UrnStep.smallLower ss * a ^ freshCount ss) := by
                  simp only [product, freshCount, pow_add]; ring
          _ ≤ s.kernel a * rowKernel a ss :=
            mul_le_mul hs.1 hh.1 (mul_nonneg ct.1.le (pow_nonneg ha.le _)) (step_kernel_pos s hp ha).le
          _ = rowKernel a (s :: ss) := rfl
      · calc
          rowKernel a (s :: ss) ≤
              (s.smallUpper * a ^ s.fresh) *
                (product UrnStep.smallUpper ss * a ^ freshCount ss) :=
                  mul_le_mul hs.2 hh.2 hk.le (mul_nonneg cp.2.1.le (pow_nonneg ha.le _))
          _ = product UrnStep.smallUpper (s :: ss) * a ^ freshCount (s :: ss) := by
            simp only [product, freshCount, pow_add]; ring

lemma row_large_bounds {ss : List UrnStep} (hv : ValidRow ss) {a : ℝ} (ha : 1 ≤ a) :
    product UrnStep.largeLower ss ≤ rowKernel a ss ∧
      rowKernel a ss ≤ product UrnStep.largeUpper ss := by
  induction ss with
  | nil => simp [product, rowKernel]
  | cons s ss ih =>
      have hp := hv s (by simp)
      have ht : ValidRow ss := fun x hx => hv x (by simp [hx])
      have hs := step_large_bounds s hp ha
      have hh := ih ht
      have ct := row_constants_pos ht
      have cp := step_constants_pos s hp
      have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
      constructor
      · exact mul_le_mul hs.1 hh.1 ct.2.2.1.le (step_kernel_pos s hp ha0).le
      · exact mul_le_mul hs.2 hh.2 (row_kernel_pos ht ha0).le cp.2.2.2.le

lemma evidence_nonneg {ι : Type*} [Fintype ι] {M : Model ι}
    (hv : Valid M) {a : ℝ} (ha : 0 < a) : 0 ≤ Evidence M a := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i).1 (row_kernel_pos (hv i).2 ha).le

lemma evidence_pos {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) {a : ℝ} (ha : 0 < a) :
    0 < Evidence M a := by
  obtain ⟨i₀, hi₀, _⟩ := hm.2
  exact Finset.sum_pos'
    (fun i _ => mul_nonneg (hv i).1 (row_kernel_pos (hv i).2 ha).le)
    ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (row_kernel_pos (hv i₀).2 ha)⟩

theorem evidence_small_bounds {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      c * a ^ d ≤ Evidence M a ∧ Evidence M a ≤ C * a ^ d := by
  classical
  obtain ⟨i₀, hi₀, hd₀⟩ := hm.2
  let c := M.weight i₀ * product UrnStep.smallLower (M.row i₀)
  let C := ∑ i, M.weight i * product UrnStep.smallUpper (M.row i)
  have hc : 0 < c := mul_pos hi₀ (row_constants_pos (hv i₀).2).1
  have hC : 0 < C := Finset.sum_pos' (fun i _ =>
    mul_nonneg (hv i).1 (row_constants_pos (hv i).2).2.1.le)
    ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (row_constants_pos (hv i₀).2).2.1⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro a ha ha1
  constructor
  · calc
      c * a ^ d ≤ M.weight i₀ * rowKernel a (M.row i₀) := by
        dsimp [c]
        rw [mul_assoc, ← hd₀]
        exact mul_le_mul_of_nonneg_left (row_small_bounds (hv i₀).2 ha ha1).1 hi₀.le
      _ ≤ Evidence M a := Finset.single_le_sum
        (fun i _ => mul_nonneg (hv i).1 (row_kernel_pos (hv i).2 ha).le)
        (Finset.mem_univ _)
  · calc
      Evidence M a ≤ ∑ i, (M.weight i * product UrnStep.smallUpper (M.row i)) * a ^ d := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : M.weight i = 0
        · simp [hi]
        · have hip : 0 < M.weight i := lt_of_le_of_ne (hv i).1 (Ne.symm hi)
          have hp := pow_le_pow_of_le_one ha.le ha1 (hm.1 i hip)
          calc
            M.weight i * rowKernel a (M.row i) ≤ M.weight i *
                (product UrnStep.smallUpper (M.row i) * a ^ freshCount (M.row i)) :=
              mul_le_mul_of_nonneg_left (row_small_bounds (hv i).2 ha ha1).2 hip.le
            _ ≤ M.weight i * (product UrnStep.smallUpper (M.row i) * a ^ d) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hp (row_constants_pos (hv i).2).2.1.le) hip.le
            _ = (M.weight i * product UrnStep.smallUpper (M.row i)) * a ^ d := by ring
      _ = C * a ^ d := (Finset.sum_mul _ _ _).symm

theorem evidence_large_bounds {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      c ≤ Evidence M a ∧ Evidence M a ≤ C := by
  classical
  obtain ⟨i₀, hi₀, _⟩ := hm.2
  let c := M.weight i₀ * product UrnStep.largeLower (M.row i₀)
  let C := ∑ i, M.weight i * product UrnStep.largeUpper (M.row i)
  have hc : 0 < c := mul_pos hi₀ (row_constants_pos (hv i₀).2).2.2.1
  have hC : 0 < C := Finset.sum_pos' (fun i _ =>
    mul_nonneg (hv i).1 (row_constants_pos (hv i).2).2.2.2.le)
    ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (row_constants_pos (hv i₀).2).2.2.2⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro a ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  constructor
  · calc
      c ≤ M.weight i₀ * rowKernel a (M.row i₀) :=
        mul_le_mul_of_nonneg_left (row_large_bounds (hv i₀).2 ha).1 hi₀.le
      _ ≤ Evidence M a := Finset.single_le_sum
        (fun i _ => mul_nonneg (hv i).1 (row_kernel_pos (hv i).2 ha0).le)
        (Finset.mem_univ _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (row_large_bounds (hv i).2 ha).2 (hv i).1

end ConcordanceAlpha
