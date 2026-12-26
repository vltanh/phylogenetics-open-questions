module
public import GuideDuration.Risk
public import GuideDuration.Attain

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

theorem sign_zones (common burn samples blocks : ℕ) (hc : 0 < common) (hb : 0 < blocks)
    (hn : 0 < samples) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (decode : Decoder burn samples blocks) (modal : ModalDecoder decode) :
    (11/15 < residual burn samples r →
      GuidedRisk common blocks exampleLaw < FullRisk common burn samples blocks exampleLaw r decode) ∧
    (residual burn samples r < 1/36 →
      FullRisk common burn samples blocks exampleLaw r decode < GuidedRisk common blocks exampleLaw) := by
  obtain ⟨a,b⟩ := history_envelope common burn samples blocks hc hn r lo hi decode modal
  have pos : (0:ℚ) < (blocks : ℚ) / ((common + blocks : ℕ) : ℚ) := by positivity
  constructor
  · intro q
    have good : 0 < leastRisk (residual burn samples r) :=
      lt_of_lt_of_le (by linarith : (0:ℚ) < -11/20 + 3/4*residual burn samples r) (le_max_right _ _)
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos pos good) a)
  · intro q
    have good : mostRisk (residual burn samples r) < 0 :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (by linarith : -1/50 + 18/25*residual burn samples r < (0:ℚ))
    exact sub_neg.mp (lt_of_le_of_lt b (mul_neg_of_pos_of_neg pos good))

theorem every_sample_length (common burn samples blocks : ℕ)
    (commonPositive : 0 < common) (blocksPositive : 0 < blocks)
    (enoughSamples : 0 < samples) (decode : Decoder burn samples blocks)
    (modal : ModalDecoder decode) :
    GuidedRisk common blocks exampleLaw <
      FullRisk common burn samples blocks exampleLaw ((1 : ℚ) / (10 * ((burn + samples : ℕ) : ℚ))) decode ∧
    FullRisk common burn samples blocks exampleLaw 1 decode <
      GuidedRisk common blocks exampleLaw := by
  let t := burn + samples
  let r := (1:ℚ) / (10 * t)
  have ht : (1:ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by unfold t; omega)
  have den : (0:ℚ) < 10 * t := by linarith
  have lo : 0 ≤ r := by unfold r; positivity
  have hi : r ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  have slow : 11/15 < residual burn samples r := by
    apply lt_of_lt_of_le _ (residual_lower _ _ enoughSamples r lo hi)
    change (11:ℚ)/15 < 1 - (t:ℚ) * (1/(10*t))
    have eq : (t:ℚ) * (1/(10*t)) = 1/10 := by
      have : (t:ℚ) ≠ 0 := by linarith
      field_simp
    rw [eq]
    norm_num
  exact ⟨(sign_zones _ _ _ _ commonPositive blocksPositive enoughSamples r lo hi decode modal).1 slow,
    (sign_zones _ _ _ _ commonPositive blocksPositive enoughSamples 1 (by norm_num) le_rfl
      decode modal).2 (by rw [residual_one]; norm_num)⟩

theorem opposite_finite_run_orderings (common burn samples blocks : ℕ)
    (commonPositive : 0 < common) (blocksPositive : 0 < blocks)
    (enoughSamples : 3 ≤ samples) (decode : Decoder burn samples blocks)
    (modal : ModalDecoder decode) :
    GuidedRisk common blocks exampleLaw <
      FullRisk common burn samples blocks exampleLaw ((1 : ℚ) / (10 * ((burn + samples : ℕ) : ℚ))) decode ∧
    FullRisk common burn samples blocks exampleLaw 1 decode <
      GuidedRisk common blocks exampleLaw := by
  exact every_sample_length common burn samples blocks commonPositive blocksPositive
    (by omega) decode modal

end GuideDuration
