module
public import SnpOracleNoise.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

private lemma realize (t v eta : ℝ) (ht : t ≤ 1) (he : 0 ≤ eta)
    (lo : t ≤ v) (hi : v ≤ t + eta*(1-t)) :
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ eta ∧ t + f*(1-t) = v := by
  rcases lt_or_eq_of_le ht with h|h
  · have p : 0 < 1-t := by linarith
    refine ⟨(v-t)/(1-t), div_nonneg (sub_nonneg.mpr lo) p.le, (div_le_iff₀ p).mpr ?_, ?_⟩
    · linarith
    · rw [div_mul_cancel₀ _ p.ne']
      ring
  · subst t
    exact ⟨0,le_rfl,he,by linarith⟩

theorem acceptance_overlap {t u eta : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (he₀ : 0 ≤ eta) (he₁ : eta ≤ 1) :
    (∃ f g : ℝ, 0 ≤ f ∧ f ≤ eta ∧ 0 ≤ g ∧ g ≤ eta ∧
      t+f*(1-t) = u+g*(1-u)) ↔ |t-u| ≤ eta * (1-min t u) := by
  have _probs := And.intro ht₀ hu₀
  constructor
  · rintro ⟨f,g,hf,af,hg,ag,e⟩
    rw [abs_le]
    have l : t ≤ t + f*(1-t) := le_add_of_nonneg_right (mul_nonneg hf (by linarith))
    have r : u ≤ u + g*(1-u) := le_add_of_nonneg_right (mul_nonneg hg (by linarith))
    have f' : f * (1-t) ≤ eta*(1-min t u) :=
      mul_le_mul af (sub_le_sub_left (min_le_left _ _) _) (by linarith) he₀
    have g' : g * (1-u) ≤ eta*(1-min t u) :=
      mul_le_mul ag (sub_le_sub_left (min_le_right _ _) _) (by linarith) he₀
    constructor <;> linarith
  · intro h
    have _cap := he₁
    have m : max t u ≤ t + eta*(1-t) ∧ max t u ≤ u + eta*(1-u) := by
      rcases le_total t u with e|e
      · rw [min_eq_left e, abs_of_nonpos (by linarith)] at h
        rw [max_eq_right e]
        exact ⟨by linarith, le_add_of_nonneg_right (mul_nonneg he₀ (by linarith))⟩
      · rw [min_eq_right e, abs_of_nonneg (by linarith)] at h
        rw [max_eq_left e]
        exact ⟨le_add_of_nonneg_right (mul_nonneg he₀ (by linarith)), by linarith⟩
    obtain ⟨f,a,b,e⟩ := realize _ _ _ ht₁ he₀ (le_max_left t u) m.1
    obtain ⟨g,c,d,hg⟩ := realize _ _ _ hu₁ he₀ (le_max_right t u) m.2
    exact ⟨f,g,a,b,c,d,e.trans hg.symm⟩

end SnpOracleNoise
