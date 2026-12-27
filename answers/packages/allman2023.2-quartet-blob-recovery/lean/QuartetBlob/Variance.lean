module

public import QuartetBlob.SampleDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

noncomputable section

open Finset

variable {m : ℕ}

theorem threshold_support {t : ℝ} {p S : Triple} (sep : Margin p m t)
    (stable : Stable p S m t) (j : Fin 3) :
    Inferred t S j ↔ AboveMin p j := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    by_contra neg
    have le := mul_le_mul_of_nonneg_left (not_lt.mp neg) (show 0 ≤ (m:ℝ) by positivity)
    linarith only [stable j k,le,h]
  intro h
  obtain ⟨k,g⟩ := sep j h
  exact ⟨k,by linarith only [stable k j,g]⟩

variable {I Ω : Type} [Fintype Ω] {D : Sample I Ω m} {w : Ω → ℝ} {p : I → Triple}

lemma covariance (law : LocusLaw w D p) (i : I) (r s : Fin m) (j : Fin 3) :
    ∑ x, w x * ((hit (D i r x) j - p i j) * (hit (D i s x) j - p i j)) =
    if r = s then p i j - (p i j)^2 else 0 := by
  let X := fun x => hit (D i r x) j
  let Y := fun x => hit (D i s x) j
  have means : ∑ x, w x * X x = p i j := law.marginal i r j
  have meanY : ∑ x, w x * Y x = p i j := law.marginal i s j
  calc
    _ = ∑ x, (w x * X x * Y x - w x * X x * p i j - w x * Y x * p i j +
        w x * (p i j)^2) := by
      apply sum_congr rfl
      intro x _
      unfold X Y
      ring
    _ = (∑ x, w x * X x * Y x) - (p i j)^2 := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
        means,meanY,law.mass]
      ring
    _ = _ := by
      split
      · rename_i e
        have u : ∑ x, w x * X x * Y x = p i j := by
          rw [←means]
          apply sum_congr rfl
          intro x _
          simp only [X,Y,e,hit]
          split <;> simp
        rw [u]
      rename_i ne
      exact sub_eq_zero.mpr (law.joint _ _ _ _ ne)

lemma cell_variance (law : LocusLaw w D p) (i : I) (j : Fin 3) :
    ∑ x, w x * (countRows D i x j - (m:ℝ)*p i j)^2 =
      (m:ℝ) * (p i j - (p i j)^2) := by
  let err := fun x r => hit (D i r x) j - p i j
  have expand (x : Ω) : countRows D i x j - (m:ℝ)*p i j = ∑ r, err x r := by
    simp [err,countRows,sum_sub_distrib]
  calc
    _ = ∑ x, ∑ r, ∑ s, w x * (err x r * err x s) := by
      apply sum_congr rfl
      intro x _
      simp only [expand,pow_two,sum_mul,mul_sum]
      exact sum_comm
    _ = ∑ r, ∑ s, ∑ x, w x * (err x r * err x s) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      unfold err
      simp [covariance law]
      ring

end

end QuartetBlobProof
