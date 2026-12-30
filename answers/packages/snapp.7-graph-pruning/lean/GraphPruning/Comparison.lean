module

public import GraphPruning.TableDefs

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

open Set

theorem tangent_le {T : ℝ} {f g df dg : ℝ → ℝ}
    (h₀ : g 0 ≤ f 0) (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (dg t) (Icc 0 T) t)
    (hd : ∀ t ∈ Icc 0 T, dg t ≤ df t) (t : ℝ) (ht : t ∈ Icc 0 T) :
    g t ≤ f t := by
  have h (x) (hx : x ∈ Icc 0 T) := (hf x hx).sub (hg x hx)
  have m : MonotoneOn (f - g) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => df x - dg x) (convex_Icc 0 T)
      (fun x hx => (h x hx).continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).mono interior_subset)
      (fun x hx => sub_nonneg.mpr (hd x (interior_subset hx)))
  exact sub_nonneg.mp ((sub_nonneg.mpr h₀).trans (m ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1))

theorem deriv_term (s : Set ℝ) (t : ℝ) (k : ℕ) :
    HasDerivWithinAt (fun y => term y (k+1)) (term t k) s t := by
  unfold term
  convert ((hasDerivAt_pow (k+1) t).hasDerivWithinAt (s := s)).div_const
    (((k+1).factorial : ℕ) : ℝ) using 1
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp

variable {X : Type*} [Fintype X] (C : ClockTable X)

theorem apply_mono {v w : X → ℝ} (h : ∀ i, v i ≤ w i) (i : X) :
    applyTable C v i ≤ applyTable C w i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (C.positive i j)

theorem deriv_sum (v : X → ℝ) (k : ℕ) (i : X) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun u => sectionSum C v (k+1) u i)
      (applyTable C (sectionSum C v k t) i) s t := by
  have h := (HasDerivWithinAt.fun_sum (u := range (k+1)) (fun j _ =>
    (deriv_term s t j).mul_const (iterateTable C v (j+1) i))).add_const (v i)
  convert h using 1
  · funext u
    rw [sectionSum, sum_range_succ']
    simp [term, iterateTable]
  · simp only [sectionSum, iterateTable, applyTable, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring

theorem section_zero (v : X → ℝ) (i : X) (k : ℕ) : sectionSum C v k 0 i = v i := by
  rw [sectionSum, sum_range_succ']
  simp [term, iterateTable]

theorem exp_update {p dp : ℝ → X → ℝ} {T : ℝ} (h : Dominates C p dp T) (i : X)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => eff C p u i)
      (Real.exp (C.rate*t) * (dp t i + C.rate * p t i)) (Icc 0 T) t := by
  have e := ((hasDerivWithinAt_id t (Icc 0 T)).const_mul C.rate).exp
  convert e.mul (h t ht i).2.1 using 1
  · rfl
  simp only [id_eq, mul_one]
  ring

theorem section_le {p dp : ℝ → X → ℝ} {T : ℝ} (h : Dominates C p dp T)
    (v : X → ℝ) (hv : ∀ i, v i ≤ p 0 i) (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (i : X) :
    sectionSum C v k t i ≤ eff C p t i := by
  have start (i : X) : v i ≤ eff C p 0 i := by simpa [eff] using hv i
  have hh (u : ℝ) (hu : u ∈ Icc 0 T) (i : X) :
      applyTable C (eff C p u) i ≤ Real.exp (C.rate*u) * (dp u i + C.rate * p u i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h u hu i).2.2 (Real.exp_pos _).le)
    unfold applyTable eff
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_left_comm ..)
  induction k generalizing t i with
  | zero =>
    have h₀ (u : ℝ) (hu : u ∈ Icc 0 T) :
        (0 : ℝ) ≤ Real.exp (C.rate*u) * (dp u i + C.rate * p u i) :=
      le_trans (sum_nonneg (fun j _ => mul_nonneg (C.positive i j)
        (mul_nonneg (Real.exp_pos _).le (h u hu j).1))) (hh u hu i)
    have hle := tangent_le (g := fun _ => v i) (dg := fun _ => 0) (start i)
      (exp_update C h i) (fun u _ => hasDerivWithinAt_const u _ _) h₀ t ht
    simpa [sectionSum,term,iterateTable] using hle
  | succ k ih =>
    exact tangent_le (g := fun u => sectionSum C v (k+1) u i)
      (dg := fun u => applyTable C (sectionSum C v k u) i)
      (by rw [section_zero]; exact start i) (exp_update C h i)
      (fun u _ => deriv_sum C v k i _ u)
      (fun u hu => (apply_mono C (ih u hu) i).trans (hh u hu i)) t ht

end GraphPruning.Proof
