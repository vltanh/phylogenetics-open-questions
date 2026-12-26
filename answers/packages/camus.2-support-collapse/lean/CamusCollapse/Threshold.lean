module
public import CamusCollapse.Bounds
public import CamusCollapse.Order
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical


theorem uniformSingle (t η : ℝ) (p : Vector) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hp : distribution p) :
    stableUnder t p η {0} ↔
      η < (1 - η) * (p 0 - p 1) ∧ η < (1 - η) * (p 0 - p 2) ∧
      (1 - η) * gap t p 1 2 + (1 - t) * η ≤ 0 ∧
      (1 - η) * gap t p 2 1 + (1 - t) * η ≤ 0 := by
  have rule (u : Vector) (hu : distribution u) :=
    single_iff t _ ht ht' (mixedLaw p u η hp hu hη hη').1
  constructor
  · intro h
    obtain ⟨h₁, -, h₃, -⟩ := (rule (atom 1) (atomDist _)).mp (h _ (atomDist _))
    obtain ⟨-, h₂, -, h₄⟩ := (rule (atom 2) (atomDist _)).mp (h _ (atomDist _))
    norm_num [gap, contaminated, atom] at h₁ h₂ h₃ h₄
    unfold gap
    exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],
      by linarith only [h₄]⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩ u hu
    apply (rule u hu).mpr
    have lo (j : Label) : (1 - η) * (p 0 - p j) - η ≤
        contaminated p η u 0 - contaminated p η u j := by
      simpa [gap] using (gapRange p u 0 η 0 j hu le_rfl zero_le_one hη).1
    exact ⟨sub_pos.mp ((sub_pos.mpr h₁).trans_le (lo 1)),
      sub_pos.mp ((sub_pos.mpr h₂).trans_le (lo 2)),
      (gapRange p u t η 1 2 hu ht ht' hη).2.trans h₃,
      (gapRange p u t η 2 1 hu ht ht' hη).2.trans h₄⟩

theorem two_label_contamination (t η : ℝ) (p : Vector)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hp : distribution p) (h12 : p 1 ≤ p 0) (h23 : p 2 < p 1)
    (hgap : 0 < gap t p 1 2) :
    stableUnder t p η {0, 1} ↔ η < gap t p 1 2 / (gap t p 1 2 + 1 + t) := by
  have _ := h23
  have den : 0 < gap t p 1 2 + 1 + t := by positivity
  rw [lt_div_iff₀ den]
  have rule (u : Vector) (hu : distribution u) :=
    pair_iff t _ ht₀ ht₁.le (mixedLaw p u η hp hu hη₀ hη₁).1
  constructor
  · intro h
    have h₂ := ((rule (atom 2) (atomDist _)).mp (h _ (atomDist _))).2
    norm_num [gap, contaminated, atom] at h₂
    unfold gap
    linarith only [h₂]
  · intro h u hu
    have hm : 0 < (1 - η) * gap t p 1 2 - (1 + t) * η := by linarith
    have hy := twoMargins p u t η _ hu ht₀ ht₁.le hη₀ hη₁ h12 le_rfl
    exact (rule u hu).mpr ⟨hm.trans_le hy.1,hm.trans_le hy.2⟩

theorem one_label_contamination (t η w : ℝ) (p : Vector)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hp : distribution p) (h12 : w < p 0) (hw₁ : p 1 = w) (hw₂ : p 2 = w) :
    stableUnder t p η {0} ↔
      η < (1 - η) * (p 0 - w) ∧ (1 - t) * η ≤ 2 * t * (1 - η) * w := by
  have _ := h12
  rw [uniformSingle t η p ht₀ ht₁ hη₀ hη₁ hp]
  simp only [gap,hw₁,hw₂,and_self,and_self_left]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,by linarith⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,by linarith⟩

theorem cutoff_retention_odds (η a b τ : ℝ)
    (hη₀ : 0 < η) (hη₁ : η < 1) (ha : 0 < a) (hb : 0 ≤ b)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    retainedError η a b < τ ↔ b / a < τ / (1 - τ) * ((1 - η) / η) := by
  have _ := hτ₀
  have h : 0 < retention η a b := by
    unfold retention
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg hη₀.le hb)
  have hτ : 0 < 1 - τ := by linarith
  unfold retainedError
  rw [div_lt_iff₀ h, div_mul_div_comm, div_lt_div_iff₀ ha (mul_pos hτ hη₀)]
  unfold retention
  constructor <;> intro h' <;> linarith only [h']

end CamusCollapse
