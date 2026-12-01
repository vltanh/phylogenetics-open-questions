module

public import GDLPooled.AlgebraDefs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace GDLPooled

theorem tripleDenom_pos {M1 M2 M3 τ : ℝ}
    (h3 : 0 < M3) (h2 : 0 ≤ M2) (ht : 0 ≤ τ) :
    0 < tripleDenom M1 M2 M3 τ := by
  unfold tripleDenom
  positivity

theorem tripleSignal_eq_one_sub_discord {M1 M2 M3 τ : ℝ}
    (h : tripleDenom M1 M2 M3 τ ≠ 0) :
    tripleSignal M1 M2 M3 τ = 1 - 3 * tripleDiscord M1 M2 M3 τ := by
  unfold tripleSignal tripleDiscord tripleDenom at *
  field_simp
  <;> nlinarith

theorem tripleConcord_eq_signal {M1 M2 M3 τ : ℝ}
    (h : tripleDenom M1 M2 M3 τ ≠ 0) :
    tripleConcord M1 M2 M3 τ = (1 + 2 * tripleSignal M1 M2 M3 τ) / 3 := by
  rw [tripleSignal_eq_one_sub_discord h]
  unfold tripleConcord
  ring

theorem tripleSignal_difference {M1 M2 M3 s t : ℝ}
    (hs : tripleDenom M1 M2 M3 s ≠ 0)
    (ht : tripleDenom M1 M2 M3 t ≠ 0) :
    tripleSignal M1 M2 M3 t - tripleSignal M1 M2 M3 s =
      M2 * (M3 - M1) * (t - s) /
        (tripleDenom M1 M2 M3 t * tripleDenom M1 M2 M3 s) := by
  unfold tripleSignal tripleDenom at *
  rw [div_sub_div _ _ ht hs]
  congr 1
  ring

theorem tripleSignal_strictMono {M1 M2 M3 s t : ℝ}
    (h3 : 0 < M3) (h2 : 0 < M2) (h13 : M1 < M3)
    (hs : 0 ≤ s) (hst : s < t) :
    tripleSignal M1 M2 M3 s < tripleSignal M1 M2 M3 t := by
  have ht : 0 ≤ t := le_trans hs (le_of_lt hst)
  have hds := tripleDenom_pos (M1 := M1) h3 (le_of_lt h2) hs
  have hdt := tripleDenom_pos (M1 := M1) h3 (le_of_lt h2) ht
  have hd := tripleSignal_difference (ne_of_gt hds) (ne_of_gt hdt)
  have hp : 0 < M2 * (M3 - M1) * (t - s) /
      (tripleDenom M1 M2 M3 t * tripleDenom M1 M2 M3 s) := by positivity
  linarith

theorem tripleSignal_lt_one {M1 M2 M3 τ : ℝ}
    (h3 : 0 < M3) (h2 : 0 ≤ M2) (h13 : M1 < M3) (ht : 0 ≤ τ) :
    tripleSignal M1 M2 M3 τ < 1 := by
  have hd := tripleDenom_pos (M1 := M1) h3 h2 ht
  rw [tripleSignal, div_lt_one hd]
  unfold tripleDenom
  linarith

theorem tripleSignal_lower {M1 M2 M3 τ : ℝ}
    (h3 : 0 < M3) (h2 : 0 ≤ M2) (h13 : M1 ≤ M3) (ht : 0 ≤ τ) :
    M1 / M3 ≤ tripleSignal M1 M2 M3 τ := by
  have hd := tripleDenom_pos (M1 := M1) h3 h2 ht
  rw [tripleSignal, div_le_div_iff₀ h3 hd]
  unfold tripleDenom
  have hp := mul_nonneg ht (mul_nonneg h2 (sub_nonneg.mpr h13))
  nlinarith

theorem recoverDispersion_signal {M1 M2 M3 τ : ℝ}
    (h2 : M2 ≠ 0) (h13 : M1 ≠ M3)
    (hd : tripleDenom M1 M2 M3 τ ≠ 0) :
    recoverDispersion M1 M2 M3 (tripleSignal M1 M2 M3 τ) = τ := by
  have hn : M3 - M1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  unfold recoverDispersion tripleSignal tripleDenom at *
  have he : 1 - (M1 + τ * M2) / (M3 + τ * M2) =
      (M3 - M1) / (M3 + τ * M2) := by field_simp [hd]; ring
  have he' : (M1 + τ * M2) / (M3 + τ * M2) * M3 - M1 =
      τ * M2 * (M3 - M1) / (M3 + τ * M2) := by field_simp [hd]; ring
  rw [he, he']
  field_simp [h2, hn, hd]

theorem tripleSignal_recoverDispersion {M1 M2 M3 δ : ℝ}
    (h2 : M2 ≠ 0) (h13 : M1 ≠ M3) (hd : δ ≠ 1) :
    tripleSignal M1 M2 M3 (recoverDispersion M1 M2 M3 δ) = δ := by
  have hn : M3 - M1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have hd' : 1 - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  unfold recoverDispersion tripleSignal tripleDenom
  have he : M3 + (δ * M3 - M1) / (M2 * (1 - δ)) * M2 =
      (M3 - M1) / (1 - δ) := by field_simp [h2, hd']; ring
  have he' : M1 + (δ * M3 - M1) / (M2 * (1 - δ)) * M2 =
      δ * (M3 - M1) / (1 - δ) := by field_simp [h2, hd']; ring
  rw [he, he']
  field_simp [hn, hd']

theorem recoverDispersion_nonneg {M1 M2 M3 δ : ℝ}
    (h3 : 0 < M3) (h2 : 0 < M2)
    (hlo : M1 / M3 ≤ δ) (hhi : δ < 1) :
    0 ≤ recoverDispersion M1 M2 M3 δ := by
  have hn : 0 ≤ δ * M3 - M1 := by
    have hh := (div_le_iff₀ h3).mp hlo
    linarith
  unfold recoverDispersion
  exact div_nonneg hn (mul_nonneg (le_of_lt h2) (le_of_lt (sub_pos.mpr hhi)))

theorem tripleSignal_range {M1 M2 M3 δ : ℝ}
    (h3 : 0 < M3) (h2 : 0 < M2) (h13 : M1 < M3) :
    (∃ τ : ℝ, 0 ≤ τ ∧ tripleSignal M1 M2 M3 τ = δ) ↔
      M1 / M3 ≤ δ ∧ δ < 1 := by
  constructor
  · rintro ⟨τ, ht, rfl⟩
    exact ⟨tripleSignal_lower h3 (le_of_lt h2) (le_of_lt h13) ht,
      tripleSignal_lt_one h3 (le_of_lt h2) h13 ht⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨recoverDispersion M1 M2 M3 δ,
      recoverDispersion_nonneg h3 h2 hlo hhi, ?_⟩
    exact tripleSignal_recoverDispersion (ne_of_gt h2) (ne_of_lt h13) (ne_of_lt hhi)

theorem tripleSignal_identifiable {M1 M2 M3 s t : ℝ}
    (h3 : 0 < M3) (h2 : 0 < M2) (h13 : M1 < M3)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tripleSignal M1 M2 M3 s = tripleSignal M1 M2 M3 t ↔ s = t := by
  constructor
  · intro h
    have hs' := recoverDispersion_signal (ne_of_gt h2) (ne_of_lt h13)
      (ne_of_gt (tripleDenom_pos (M1 := M1) h3 (le_of_lt h2) hs))
    have ht' := recoverDispersion_signal (ne_of_gt h2) (ne_of_lt h13)
      (ne_of_gt (tripleDenom_pos (M1 := M1) h3 (le_of_lt h2) ht))
    rw [h] at hs'
    exact hs'.symm.trans ht'
  · rintro rfl
    rfl

theorem tripleSignal_degenerate {M2 M3 τ : ℝ}
    (hd : tripleDenom M3 M2 M3 τ ≠ 0) :
    tripleSignal M3 M2 M3 τ = 1 := by
  exact div_self hd

end GDLPooled
