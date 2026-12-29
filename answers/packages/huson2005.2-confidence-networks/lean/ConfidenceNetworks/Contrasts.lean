module

public import ConfidenceNetworks.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem precision_pos {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {b : ℕ} (hb : 0 < b) (hl : b ≤ n) :
    0 < precision w b := by
  let z : Fin n := ⟨0, by omega⟩
  exact sum_pos' (fun i _ => by split <;> simp [(hw i).le])
    ⟨z, mem_univ z, by simpa [z, hb] using hw z⟩

theorem precision_succ (w : Fin n → ℝ) (b : Fin n) :
    precision w (b.val + 1) = precision w b.val + w b := by
  have h : ∀ i : Fin n, (if i.val < b.val + 1 then w i else 0) =
      (if i.val < b.val then w i else 0) + if i = b then w i else 0 := by
    intro i
    split_ifs <;> first | simp | omega
    all_goals omega
  simp only [precision, h, sum_add_distrib]
  simp

def factor (w : Fin n → ℝ) (b : Fin n) :=
  Real.sqrt (precision w b.val * w b / precision w (b.val + 1))

def coeff (w : Fin n → ℝ) (b i : Fin n) : ℝ :=
  if b.val = 0 then Real.sqrt (precision w n) * (w i / precision w n) else
    factor w b * ((if i.val < b.val then w i else 0) / precision w b.val -
      if i = b then 1 else 0)

theorem coeff_sum {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (b : Fin n) :
    ∑ i, coeff w b i = if b.val = 0 then Real.sqrt (precision w n) else 0 := by
  by_cases h : b.val = 0
  · have hn : 0 < precision w n := precision_pos hw (by omega) le_rfl
    have e : (∑ i, w i) = precision w n := by simp [precision]
    simp [coeff, h, ← mul_sum, ← sum_div, e, hn.ne']
  · have hb : 0 < precision w b.val := precision_pos hw (by omega) b.isLt.le
    simp only [coeff, h, ↓reduceIte, ← mul_sum, sum_sub_distrib, ← sum_div]
    change factor w b * (precision w b.val / precision w b.val - _) = 0
    simp [hb.ne']

theorem coeff_apply {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (b : Fin n) (z : Fin n → ℝ) :
    ∑ i, coeff w b i * z i / w i =
      if b.val = 0 then Real.sqrt (precision w n) * ((∑ i, z i) / precision w n) else
      factor w b * ((∑ i, if i.val < b.val then z i else 0) / precision w b.val - z b / w b) := by
  by_cases h : b.val = 0
  · simp only [coeff, h, ↓reduceIte, sum_div, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he := (hw i).ne'
    field_simp
  · have e : ∀ i, coeff w b i * z i / w i =
        factor w b * ((if i.val < b.val then z i else 0) / precision w b.val -
          if i = b then z i / w i else 0) := by
      intro i
      have he := (hw i).ne'
      simp only [coeff, h, ↓reduceIte]
      split_ifs <;> field_simp <;> ring
    simp [h, e, ← mul_sum, sum_sub_distrib, ← sum_div]

theorem coeff_zero {w : Fin n → ℝ} {b d : Fin n} (hd : d.val ≠ 0) (h : d < b) :
    coeff w d b = 0 := by
  simp [coeff, hd, (not_lt_of_ge h.le : ¬ b.val < d.val), h.ne']

theorem coeff_offdiag {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (b d : Fin n)
    (hd : d.val ≠ 0) (h : b.val = 0 ∨ d < b) : ∑ i, coeff w b i * coeff w d i / w i = 0 := by
  rw [coeff_apply hw b (coeff w d)]
  split
  · simp [coeff_sum hw d, hd]
  · next hb =>
    have hdb := h.resolve_left hb
    have he : (∑ i : Fin n, if i.val < b.val then coeff w d i else 0) = ∑ i, coeff w d i := by
      refine sum_congr rfl fun i _ => ?_
      split
      · rfl
      · exact (coeff_zero hd (lt_of_lt_of_le hdb (by omega))).symm
    rw [he]
    simp [coeff_zero hd hdb, coeff_sum hw d, hd]

theorem coeff_diag {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (b : Fin n) :
    ∑ i, coeff w b i * coeff w b i / w i = 1 := by
  rw [coeff_apply hw b (coeff w b)]
  split
  · next h =>
    have hn : 0 < precision w n := precision_pos hw (by omega) le_rfl
    rw [coeff_sum hw b, ite_eq_left h, ← mul_div_assoc, ← sq, Real.sq_sqrt hn.le, div_self hn.ne']
  · next h =>
    have hb : 0 < precision w b.val := precision_pos hw (by omega) b.isLt.le
    have hn : 0 < precision w (b.val + 1) := precision_pos hw (by omega) b.isLt
    have he : (∑ i : Fin n, if i.val < b.val then coeff w b i else 0) = factor w b := by
      have ha : ∀ i, (if i.val < b.val then coeff w b i else 0) =
          factor w b * ((if i.val < b.val then w i else 0) / precision w b.val) := by
        intro i
        by_cases hi : i.val < b.val
        · simp [coeff, h, hi, (Fin.lt_def.mpr hi).ne]
        · simp [hi]
      simp only [ha, ← mul_sum, ← sum_div]
      change factor w b * (precision w b.val / precision w b.val) = _
      simp [hb.ne']
    have hs : coeff w b b = -factor w b := by simp [coeff, h]
    have hf : (factor w b)^2 = precision w b.val * w b / precision w (b.val + 1) :=
      Real.sq_sqrt (by have := hw b; positivity)
    have := hw b
    rw [he, hs, show factor w b * (factor w b / precision w b.val - -factor w b / w b) =
      (factor w b)^2 * ((precision w b.val + w b) / (precision w b.val * w b)) by
        field_simp
        ring, hf, ← precision_succ]
    field_simp

theorem coeff_orthogonal {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (b d : Fin n) :
    ∑ i, coeff w b i * coeff w d i / w i = if b = d then 1 else 0 := by
  split
  · next h => exact h ▸ coeff_diag hw b
  · by_cases h : d.val ≠ 0 ∧ (b.val = 0 ∨ d < b)
    · exact coeff_offdiag hw b d h.1 h.2
    · simpa only [mul_comm] using coeff_offdiag hw d b (by omega) (by omega)

end ConfidenceNetworks
