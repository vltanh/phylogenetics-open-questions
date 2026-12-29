module

public import QuartetBlob.Variance

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

noncomputable section

open Finset

variable {m : ℕ}

lemma spread (t : ℝ) (z : Triple) (ht : 0 ≤ t) (i j : Fin 3) (lt : t < z i - z j) :
    t^2 ≤ 2 * ∑ k, (z k)^2 := by
  have ne : i ≠ j := by rintro rfl; linarith
  have s : ({i,j} : Finset (Fin 3)) ⊆ univ := subset_univ _
  have h : (z i)^2 + (z j)^2 ≤ ∑ k, (z k)^2 := by
    rw [←sum_pair (f:=fun k => (z k)^2) ne]
    exact sum_le_sum_of_subset_of_nonneg s (fun k _ _ => sq_nonneg _)
  nlinarith only [h,sq_nonneg (z i + z j),sq_lt_sq' (by linarith : - (z i - z j) < t) lt]

lemma unit_energy (v : Triple) (hv : v 0 + v 1 + v 2 = 1) :
    3 * (∑ j, (v j - (v j)^2)) ≤ 2 := by
  rw [Fin.sum_univ_three]
  nlinarith only [hv,sq_nonneg (v 0 - 1/3),sq_nonneg (v 1 - 1/3),sq_nonneg (v 2 - 1/3)]

variable {I Ω : Type} [Fintype Ω] {D : Sample I Ω m} {w : Ω → ℝ} {p : I → Triple}

def energy (D : Sample I Ω m) (p : I → Triple) (i : I) (x : Ω) :=
  ∑ j, (countRows D i x j - (m:ℝ)*p i j)^2

lemma row_energy (law : LocusLaw w D p) (i : I) :
    3 * (∑ x, w x * energy D p i x) ≤ 2 * (m:ℝ) := by
  unfold energy
  simp only [mul_sum]
  rw [sum_comm]
  simp only [←mul_sum,cell_variance law]
  have h := mul_le_mul_of_nonneg_left (unit_energy (p i) (law.normalized i))
    (show 0 ≤ (m:ℝ) by positivity)
  linarith only [h]

variable [Fintype I]

omit [Fintype Ω] in
lemma bad_cell {t : ℝ} (ht : 0 ≤ t) (sep : ∀ i, Margin (p i) m t) {x : Ω}
    (bad : mistake t D p x) :
    t^2 ≤ 2 * ∑ i, energy D p i x := by
  classical
  obtain ⟨i,j,h⟩ := bad
  have u : ¬ Stable (p i) (countRows D i x) m t :=
    fun ok => h (threshold_support (sep i) ok j)
  unfold Stable at u
  simp only [not_forall,not_le] at u
  obtain ⟨k,l,v⟩ := u
  have low : energy D p i x ≤ ∑ y, energy D p y x :=
    single_le_sum (f := fun y => energy D p y x)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ _)
  exact (spread t (fun j => countRows D i x j - (m:ℝ)*p i j) ht k l v).trans
    (mul_le_mul_of_nonneg_left low (by norm_num))

theorem finite_support_bound {t : ℝ} (law : LocusLaw w D p) (ht : 0 ≤ t)
    (sep : ∀ i, Margin (p i) m t) :
    3 * t^2 * errorMass w D p t ≤ 4 * (m:ℝ) * Fintype.card I := by
  classical
  have point (x : Ω) :
      t^2 * (if mistake t D p x then w x else 0) ≤
      2 * (∑ i, w x * energy D p i x) := by
    split
    · rename_i h
      rw [←mul_sum]
      have := mul_le_mul_of_nonneg_left (bad_cell ht sep h) (law.positive x)
      linarith only [this]
    rw [mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
      mul_nonneg (law.positive _) (sum_nonneg fun _ _ => sq_nonneg _))
  have u := sum_le_sum (s := univ) (fun x _ => point x)
  rw [←mul_sum,←mul_sum,sum_comm] at u
  have v := sum_le_sum (s := univ) (fun i _ => row_energy law i)
  rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul] at v
  unfold errorMass
  linarith only [u,v]

end

end QuartetBlobProof
