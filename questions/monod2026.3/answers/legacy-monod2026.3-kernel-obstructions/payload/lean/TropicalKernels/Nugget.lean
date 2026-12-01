import TropicalKernels.Radial

/-!
The all-taxon radial classification without a continuity hypothesis.
The value at zero may exceed the common value at every positive radius.
Zero-distance classes, rather than only individual diagonal entries, carry
that excess.  Consequently the converse also covers repeated/projectively
equal tree points.  This file is source-reviewed, not kernel-compiled.
-/

namespace TropicalKernels
open scoped BigOperators
noncomputable section

/-- A two-block metric with independently chosen within- and between-block scales. -/
def twoScaleDist (m : ℕ) (a b : ℝ) (i j : Fin 2 × Fin m) : ℝ :=
  if i = j then 0 else if i.1 = j.1 then a else b

def equilateralDist (m : ℕ) (r : ℝ) (i j : Fin m) : ℝ :=
  if i = j then 0 else r

/-- A finite zero-distance class, used as a concrete quotient label. -/
def zeroClass {α : Type*} [Fintype α] (D : α → α → ℝ) (i : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun j => D i j = 0)

theorem two_scale_metric (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ 2 * b) :
    MetricArray (twoScaleDist m a b) := by
  classical
  constructor
  · intro i j
    unfold twoScaleDist
    split_ifs <;> linarith
  · intro i
    simp [twoScaleDist]
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    by_cases hrow : i.1 = j.1
    · simp [twoScaleDist, hij, Ne.symm hij, hrow, hrow.symm]
    · simp [twoScaleDist, hij, Ne.symm hij, hrow, Ne.symm hrow]
  · intro i j k
    by_cases hik : i = k
    · subst k
      have hi : 0 ≤ twoScaleDist m a b i j := by
        unfold twoScaleDist; split_ifs <;> linarith
      have hj : 0 ≤ twoScaleDist m a b j i := by
        unfold twoScaleDist; split_ifs <;> linarith
      simpa [twoScaleDist] using add_nonneg hi hj
    by_cases hij : i = j
    · subst j; simp [twoScaleDist]
    by_cases hjk : j = k
    · subst k; simp [twoScaleDist]
    unfold twoScaleDist
    simp only [hij, hjk, hik, if_false]
    split_ifs <;> simp_all <;> linarith

theorem two_scale_radial_quadratic (m : ℕ) (a b : ℝ) (ψ : ℝ → ℝ) :
    qform (fun i j => ψ (twoScaleDist m a b i j)) (bipartiteWeight m) =
      2 * (m : ℝ) * (ψ 0 + ((m : ℝ) - 1) * ψ a - (m : ℝ) * ψ b) := by
  classical
  have hrow (i : Fin m) :
      (∑ j : Fin m, ψ (if i = j then 0 else a)) =
        ψ 0 + ((m : ℝ) - 1) * ψ a := by
    simp_rw [apply_ite ψ]
    exact diagonal_row_sum m (ψ 0) (ψ a) i
  simp only [qform, Fintype.sum_prod_type, Fin.sum_univ_two,
    twoScaleDist, bipartiteWeight, Prod.mk.injEq]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow]
  ring

theorem metric_universal_scale_order (ψ : ℝ → ℝ) (hψ : MetricUniversalPSD ψ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ 2 * b) :
    ψ b ≤ ψ a := by
  by_contra h
  obtain ⟨m, _, hneg⟩ := radial_drop_witness (ψ 0) (ψ b) (ψ a) (lt_of_not_ge h)
  have hp := hψ (Fin 2 × Fin m) (twoScaleDist m a b)
    (two_scale_metric m a b ha hb hab) (bipartiteWeight m)
  rw [two_scale_radial_quadratic] at hp
  linarith

theorem metric_universal_positive_multiples (ψ : ℝ → ℝ)
    (hψ : MetricUniversalPSD ψ) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ψ (((n : ℝ) + 1) * r) = ψ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hnr : 0 ≤ (n : ℝ) * r := mul_nonneg hn hr.le
    have hp : 0 ≤ ((n : ℝ) + 1) * r := by positivity
    have hq : 0 ≤ ((n : ℝ) + 2) * r := by positivity
    have h₁ := metric_universal_scale_order ψ hψ
      (((n : ℝ) + 1) * r) (((n : ℝ) + 2) * r) hp hq (by nlinarith)
    have h₂ := metric_universal_scale_order ψ hψ
      (((n : ℝ) + 2) * r) (((n : ℝ) + 1) * r) hq hp (by nlinarith)
    have heq := le_antisymm h₁ h₂
    simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using heq.trans ih

theorem metric_universal_positive_constant (ψ : ℝ → ℝ)
    (hψ : MetricUniversalPSD ψ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ψ r = ψ s := by
  have hle (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ψ a ≤ ψ b := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
    have hba : b < (n : ℝ) * a := (div_lt_iff₀ ha).mp hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hna : 0 ≤ (n : ℝ) * a := mul_nonneg hn0 ha.le
    have hlarge : b ≤ 2 * (((n : ℝ) + 1) * a) := by nlinarith
    have horder := metric_universal_scale_order ψ hψ b (((n : ℝ) + 1) * a)
      hb.le (by positivity) hlarge
    rwa [metric_universal_positive_multiples ψ hψ a ha n] at horder
  exact le_antisymm (hle r s hr hs) (hle s r hs hr)

theorem equilateral_metric (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    MetricArray (equilateralDist m r) := by
  classical
  constructor
  · intro i j
    unfold equilateralDist
    split_ifs <;> linarith
  · intro i
    simp [equilateralDist]
  · intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [equilateralDist, h, Ne.symm h]
  · intro i j k
    unfold equilateralDist
    split_ifs <;> simp_all <;> linarith

theorem equilateral_radial_quadratic (m : ℕ) (r : ℝ) (ψ : ℝ → ℝ) :
    qform (fun i j => ψ (equilateralDist m r i j)) (fun _ => 1) =
      (m : ℝ) * (ψ 0 + ((m : ℝ) - 1) * ψ r) := by
  classical
  have hrow (i : Fin m) :
      (∑ j : Fin m, ψ (if i = j then 0 else r)) =
        ψ 0 + ((m : ℝ) - 1) * ψ r := by
    simp_rw [apply_ite ψ]
    exact diagonal_row_sum m (ψ 0) (ψ r) i
  simp [qform, equilateralDist, hrow]

theorem metric_universal_every_nonnegative (ψ : ℝ → ℝ)
    (hψ : MetricUniversalPSD ψ) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ψ r := by
  by_contra h
  obtain ⟨m, _, hneg⟩ := radial_drop_witness (ψ 0) 0 (ψ r) (lt_of_not_ge h)
  have hp := hψ (Fin m) (equilateralDist m r) (equilateral_metric m r hr)
    (fun _ => 1)
  rw [equilateral_radial_quadratic] at hp
  nlinarith

/-- Equal finite labels have a Gram matrix of one-hot indicator vectors. -/
theorem equality_kernel_gram {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (c : α → ℝ) :
    qform (fun i j => if f i = f j then 1 else 0) c =
      ∑ b : β, (∑ i : α, if f i = b then c i else 0) ^ 2 := by
  classical
  symm
  calc
    (∑ b : β, (∑ i : α, if f i = b then c i else 0) ^ 2) =
        ∑ b : β, ∑ i : α, ∑ j : α,
          (if f i = b then c i else 0) * (if f j = b then c j else 0) := by
      simp_rw [pow_two, Fintype.sum_mul_sum]
    _ = ∑ i : α, ∑ j : α, ∑ b : β,
          (if f i = b then c i else 0) * (if f j = b then c j else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = qform (fun i j => if f i = f j then 1 else 0) c := by
      unfold qform
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : f i = f j
      · have ht : ∀ b : β,
            (if f i = b then c i else 0) * (if f j = b then c j else 0) =
              if f j = b then c i * c j else 0 := by
          intro b
          by_cases hb : f j = b <;> simp [hij, hb]
        simp_rw [ht]
        simp [hij]
      · have hz : ∀ b : β,
            (if f i = b then c i else 0) * (if f j = b then c j else 0) = 0 := by
          intro b
          by_cases hi : f i = b
          · have hj : f j ≠ b := fun h => hij (hi.trans h.symm)
            simp [hj]
          · simp [hi]
        simp [hz, hij]

theorem equality_kernel_psd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) :
    PSD (fun i j => if f i = f j then 1 else 0) := by
  intro c
  rw [equality_kernel_gram]
  exact Finset.sum_nonneg (fun b _ => sq_nonneg _)

theorem zero_class_eq_iff {α : Type*} [Fintype α]
    (D : α → α → ℝ) (hD : MetricArray D) (i j : α) :
    zeroClass D i = zeroClass D j ↔ D i j = 0 := by
  classical
  constructor
  · intro heq
    have hj : j ∈ zeroClass D j := by simp [zeroClass, hD.diagonal]
    rw [← heq] at hj
    simpa [zeroClass] using hj
  · intro hij
    have heq : ∀ k, D i k = D j k := by
      intro k
      have h₁ := hD.triangle i j k
      have h₂ := hD.triangle j i k
      rw [hD.symmetric j i, hij] at h₂
      rw [hij] at h₁
      linarith
    ext k
    simp [zeroClass, heq k]

/-- The nugget is applied to all zero-distance pairs, including duplicates. -/
theorem metric_nugget_sufficient (ψ : ℝ → ℝ) (A B : ℝ)
    (hA : ψ 0 = A) (hB : ∀ r, 0 < r → ψ r = B)
    (hB0 : 0 ≤ B) (hAB : B ≤ A) : MetricUniversalPSD ψ := by
  classical
  intro α _ _ D hD c
  let f : α → Finset α := zeroClass D
  have hprofile : ∀ i j, ψ (D i j) =
      B + (A - B) * (if f i = f j then 1 else 0) := by
    intro i j
    by_cases hz : D i j = 0
    · have hf : f i = f j := (zero_class_eq_iff D hD i j).mpr hz
      simp only [hz, hA, hf, if_true, mul_one]
      ring
    · have hf : f i ≠ f j := fun h => hz ((zero_class_eq_iff D hD i j).mp h)
      have hp := hB (D i j) (lt_of_le_of_ne (hD.nonneg i j) (Ne.symm hz))
      simp [hp, hf]
  have hdecomp : qform (fun i j => ψ (D i j)) c =
      B * (∑ i, c i) ^ 2 +
        (A - B) * qform (fun i j => if f i = f j then 1 else 0) c := by
    rw [← constant_qform B c]
    simp only [qform, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hprofile]
    ring
  rw [hdecomp]
  exact add_nonneg (mul_nonneg hB0 (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hAB) (equality_kernel_psd f c))

theorem metric_universal_nugget_iff (ψ : ℝ → ℝ) :
    MetricUniversalPSD ψ ↔
      0 ≤ ψ 1 ∧ ψ 1 ≤ ψ 0 ∧ ∀ r, 0 < r → ψ r = ψ 1 := by
  constructor
  · intro h
    exact ⟨metric_universal_every_nonnegative ψ h 1 (by norm_num),
      metric_universal_bound ψ h 1 (by norm_num),
      fun r hr => metric_universal_positive_constant ψ h r 1 hr (by norm_num)⟩
  · rintro ⟨h0, hle, hconstant⟩
    exact metric_nugget_sufficient ψ (ψ 0) (ψ 1) rfl hconstant h0 hle

/-- Tropical distance is a pseudometric even on an empty coordinate type. -/
theorem tropical_distance_metric_array {α ι : Type*} [Fintype ι]
    (u : α → ι → ℝ) : MetricArray (fun i j => tropicalDist (u i) (u j)) := by
  have hself (v w : ι → ℝ) := (tropicalDist_le_iff v w _).mp le_rfl
  have hsym (v w : ι → ℝ) : tropicalDist v w ≤ tropicalDist w v := by
    apply (tropicalDist_le_iff _ _ _).mpr
    refine ⟨(hself w v).1, ?_⟩
    intro i j
    have h := (hself w v).2 j i
    linarith
  constructor
  · intro i j
    exact (hself (u i) (u j)).1
  · intro i
    apply le_antisymm
    · apply (tropicalDist_le_iff _ _ _).mpr
      exact ⟨le_rfl, fun _ _ => by simp⟩
    · exact (hself (u i) (u i)).1
  · intro i j
    exact le_antisymm (hsym (u i) (u j)) (hsym (u j) (u i))
  · intro i j k
    apply (tropicalDist_le_iff _ _ _).mpr
    refine ⟨add_nonneg (hself (u i) (u j)).1 (hself (u j) (u k)).1, ?_⟩
    intro a b
    have h₁ := (hself (u i) (u j)).2 a b
    have h₂ := (hself (u j) (u k)).2 a b
    linarith

theorem metric_universal_implies_caterpillar (ψ : ℝ → ℝ)
    (hψ : MetricUniversalPSD ψ) : CaterpillarUniversalPSD ψ := by
  intro α _ _ q h _
  exact hψ α (fun i j => tropicalDist (caterpillar (h i)) (caterpillar (h j)))
    (tropical_distance_metric_array (fun i => caterpillar (h i)))

theorem caterpillar_universal_nugget_iff (ψ : ℝ → ℝ) :
    CaterpillarUniversalPSD ψ ↔
      0 ≤ ψ 1 ∧ ψ 1 ≤ ψ 0 ∧ ∀ r, 0 < r → ψ r = ψ 1 := by
  constructor
  · intro h
    exact (metric_universal_nugget_iff ψ).mp (caterpillar_universal_implies_metric ψ h)
  · intro h
    exact metric_universal_implies_caterpillar ψ ((metric_universal_nugget_iff ψ).mpr h)

end
end TropicalKernels
