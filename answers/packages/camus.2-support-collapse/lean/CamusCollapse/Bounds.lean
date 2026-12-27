module
public import CamusCollapse.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical


theorem atomDist (i : Label) : distribution (atom i) := by
  exact ⟨fun j => by simp [atom]; split <;> norm_num, by simp [atom]⟩

theorem mixedLaw (p u : Vector) (η : ℝ) (hp : distribution p) (hu : distribution u)
    (hη : 0 ≤ η) (hη' : η ≤ 1) : distribution (contaminated p η u) := by
  constructor
  · exact fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hη') (hp.1 i))
      (mul_nonneg hη (hu.1 i))
  · simp only [contaminated, sum_add_distrib, ← mul_sum, hp.2, hu.2]
    ring

theorem gapRange (p u : Vector) (t η : ℝ) (i j : Label) (hu : distribution u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : 0 ≤ η) :
    (1 - η) * gap t p i j - (1 + t) * η ≤ gap t (contaminated p η u) i j ∧
    gap t (contaminated p η u) i j ≤ (1 - η) * gap t p i j + (1 - t) * η := by
  have hone (q : Label) : u q ≤ 1 :=
    (single_le_sum (f := u) (fun k _ => hu.1 k) (mem_univ q)).trans_eq hu.2
  have h₁ : 0 ≤ (1 - t) * η := mul_nonneg (by linarith) hη
  have h₂ : 0 ≤ (1 + t) * η := by positivity
  unfold gap contaminated
  constructor
  · linarith only [mul_nonneg h₁ (hu.1 i),mul_le_mul_of_nonneg_left (hone j) h₂]
  · linarith only [mul_nonneg h₂ (hu.1 j),mul_le_mul_of_nonneg_left (hone i) h₁]

theorem twoMargins (p u : Vector) (t η g : ℝ) (hu : distribution u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (h01 : p 1 ≤ p 0) (hg : g ≤ (1 - η) * gap t p 1 2 - (1 + t) * η) :
    g ≤ gap t (contaminated p η u) 0 2 ∧ g ≤ gap t (contaminated p η u) 1 2 := by
  refine ⟨le_trans (le_trans hg ?_) (gapRange p u t η 0 2 hu ht ht' hη).1,
    hg.trans (gapRange p u t η 1 2 hu ht ht' hη).1⟩
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left h01
    (mul_nonneg (sub_nonneg.mpr hη') (sub_nonneg.mpr ht'))]

theorem oneMargins (p u : Vector) (t η g : ℝ) (hu : distribution u)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hη : 0 ≤ η)
    (h₁ : g ≤ (1 - η) * (p 0 - p 1) - η) (h₂ : g ≤ (1 - η) * (p 0 - p 2) - η)
    (h₃ : g ≤ -((1 - η) * gap t p 1 2 + (1 - t) * η))
    (h₄ : g ≤ -((1 - η) * gap t p 2 1 + (1 - t) * η)) :
    g ≤ contaminated p η u 0 - contaminated p η u 1 ∧
    g ≤ contaminated p η u 0 - contaminated p η u 2 ∧
    g ≤ -gap t (contaminated p η u) 1 2 ∧ g ≤ -gap t (contaminated p η u) 2 1 := by
  refine ⟨h₁.trans ?_, h₂.trans ?_,
    h₃.trans (neg_le_neg (gapRange p u t η 1 2 hu ht ht' hη).2),
    h₄.trans (neg_le_neg (gapRange p u t η 2 1 hu ht ht' hη).2)⟩
  · simpa [gap] using (gapRange p u 0 η 0 1 hu le_rfl zero_le_one hη).1
  · simpa [gap] using (gapRange p u 0 η 0 2 hu le_rfl zero_le_one hη).1

end CamusCollapse
