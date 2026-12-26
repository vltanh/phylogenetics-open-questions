module
public import HotReplica.Hot
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HotReplica
open MeasureTheory Set
open scoped Classical

variable {J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem telescope (H : J → V →ₗ[ℝ] V)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (l : List J) (f : V) :
    ‖f‖^2 - ‖l.foldr (fun i x => H i x) f‖^2 ≤
      (l.map (fun i => ‖f - H i f‖^2)).sum := by
  induction l generalizing f with
  | nil => simp
  | cons i l ih =>
    have eq : ∀ l : List J, ∀ v,
        H i (l.foldr (fun j x => H j x) v) = l.foldr (fun j x => H j x) (H i v) := by
      intro r
      induction r with
      | nil => exact fun _ => rfl
      | cons j r step =>
        intro v
        simp only [List.foldr_cons, comm i j, step]
    have drop : ∀ l : List J, ∀ v, ‖l.foldr (fun j x => H j x) v‖^2 ≤ ‖v‖^2 := by
      intro r
      induction r with
      | nil => exact fun _ => le_rfl
      | cons j r step =>
        intro v
        rw [List.foldr_cons]
        apply le_trans _ (step v)
        generalize List.foldr _ _ _ = u
        nlinarith [decomp j u, sq_nonneg ‖u - H j u‖]
    have sub : ∀ r : List J, ∀ u v,
        r.foldr (fun j x => H j x) (u-v) =
        r.foldr (fun j x => H j x) u - r.foldr (fun j x => H j x) v := by
      intro r
      induction r with
      | nil => exact fun _ _ => rfl
      | cons j r step =>
        intro u v
        simp only [List.foldr_cons, step, map_sub]
    have d := drop l (f - H i f)
    rw [sub, ← eq] at d
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    linarith [ih f, decomp i (l.foldr (fun j x => H j x) f)]

theorem contract (H : J → V →ₗ[ℝ] V) (B : V → V) (l : List J) {e : ℝ}
    (non : 0 < l.length) (he : 0 < e)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (erase : ∀ f, l.foldr (fun i x => H i x) f = 0)
    (res : ∀ i f, ‖B f - e • H i f‖ ≤ (1-e) * ‖f‖)
    (f : V) : ‖B f‖ ≤ contractionFactor e l.length * ‖f‖ := by
  have one (i : J) : e * ‖f - H i f‖^2 ≤ 2 * ‖f‖ * (‖f‖ - ‖B f‖) := by
    have h := (norm_le_insert' (B f) (e • H i f)).trans
      (add_le_add_right (res i f) ‖e • H i f‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he] at h
    nlinarith [mul_nonneg he.le (sq_nonneg (‖f‖ - ‖H i f‖)),
      mul_le_mul_of_nonneg_left h (norm_nonneg f), congrArg (e * ·) (decomp i f)]
  have sum (r : List J) : e * (r.map (fun i => ‖f - H i f‖^2)).sum ≤
      (r.length : ℝ) * (2 * ‖f‖ * (‖f‖ - ‖B f‖)) := by
    induction r with
    | nil => simp
    | cons i r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [one i]
  have t := telescope H decomp comm l f
  rw [erase, norm_zero] at t
  have pos : (0:ℝ) < l.length := by exact_mod_cast non
  by_cases hf : ‖f‖ = 0
  · obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil l (List.ne_nil_of_length_pos non)
    have h := res i f
    rw [norm_eq_zero.mp hf, map_zero, smul_zero, sub_zero, norm_zero, mul_zero] at h
    rwa [norm_eq_zero.mp hf, norm_zero, mul_zero]
  unfold contractionFactor
  rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf))
  nlinarith [sum l, mul_le_mul_of_nonneg_left t he.le]

end HotReplica
