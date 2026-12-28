module

public import CalibratedDates.EpochDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open Real

variable {S : Type*} [Fintype S] {r : S → ℕ} {d : ℕ}

theorem branch_integral {j : ℕ} (h : j < d) (c t : ℝ) :
    (∫ u in (0:ℝ)..t, exp (-(d:ℝ)*u) * (c * exp (-(j:ℝ)*(t-u)))) =
      c/((d:ℝ)-j) * exp (-(j:ℝ)*t) - c/((d:ℝ)-j) * exp (-(d:ℝ)*t) := by
  have h' : (j:ℝ) < d := by exact_mod_cast h
  have h₁ : (j:ℝ) - d ≠ 0 := sub_ne_zero.mpr h'.ne
  have h₂ : (d:ℝ) - j ≠ 0 := sub_ne_zero.mpr h'.ne'
  have he (u : ℝ) : exp (-(d:ℝ)*u) * (c * exp (-(j:ℝ)*(t-u))) =
      (c*exp (-(j:ℝ)*t))*exp (((j:ℝ)-d)*u) := by
    rw [mul_left_comm, mul_assoc, ← exp_add,← exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp h₁, integral_exp,mul_zero,exp_zero,smul_eq_mul]
  have ha : exp (-(j:ℝ)*t) * exp (((j:ℝ)-d)*t) = exp (-(d:ℝ)*t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [show (j:ℝ)-d = -((d:ℝ)-j) from by ring] at *
  field_simp
  ring_nf at ha ⊢
  linear_combination -c * ha

private theorem collected_sum (hr : ∀ x, r x < d) (a : S → ℕ → ℝ) (t : ℝ) :
    ∑ x, series (r x) (a x) t = ∑ j ∈ range d, collected r a j * exp (-(j:ℝ)*t) := by
  simp only [collected,sum_mul]
  rw [sum_comm (s := range d)]
  refine sum_congr rfl fun x _ => ?_
  unfold series
  refine Eq.trans ?_ (sum_subset (range_mono (hr x)) (fun j _ hj => ?_))
  · refine sum_congr rfl (fun j hj => ?_)
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
  · have : ¬ j ≤ r x := by simpa using hj
    rw [ite_eq_right this,zero_mul]

theorem epoch (hr : ∀ x, r x < d) (a : S → ℕ → ℝ) (v t : ℝ) :
    series d (advance d v (collected r a)) t =
      exp (-(d:ℝ)*t)*v +
      ∫ u in (0:ℝ)..t, exp (-(d:ℝ)*u) * ∑ x, series (r x) (a x) (t-u) := by
  simp_rw [collected_sum hr a, mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (f := fun j u => exp (-(d:ℝ)*u) * (collected r a j * exp (-(j:ℝ)*(t-u))))
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  let b := collected r a
  have h₁ : ∑ j ∈ range d, (∫ u in (0:ℝ)..t,
      exp (-(d:ℝ)*u) * (b j * exp (-(j:ℝ)*(t-u)))) =
      ∑ j ∈ range d, (b j/((d:ℝ)-j) * exp (-(j:ℝ)*t) - b j/((d:ℝ)-j) * exp (-(d:ℝ)*t)) :=
    sum_congr rfl (fun _ hj => branch_integral (mem_range.mp hj) _ _)
  have h₂ : ∑ j ∈ range d, advance d v b j * exp (-(j:ℝ)*t) =
      ∑ j ∈ range d, b j/((d:ℝ)-j) * exp (-(j:ℝ)*t) := by
    refine sum_congr rfl fun j hj => ?_
    rw [advance,ite_eq_right (mem_range.mp hj).ne]
  change series d (advance d v b) t = exp (-(d:ℝ)*t)*v + _
  rw [series,sum_range_succ,h₂,advance,ite_eq_left rfl,h₁,sum_sub_distrib,← sum_mul]
  ring

variable {A : Type*} {rate : A → ℕ} {next : A → List A}

theorem compile_correct (h : ∀ x y, y ∈ next x → rate y < rate x)
    (v : A → ℝ) (n : ℕ) (x : A) (t : ℝ) :
    series (rate x) (compileEpoch rate next v n x) t =
      backward rate next v n x t := by
  induction n generalizing x t with
  | zero =>
    simp [series,compileEpoch,ite_mul,mul_comm,backward]
  | succ n ih =>
    have he := epoch
      (r := fun j : Fin (next x).length => rate ((next x).get j))
      (fun j => h x _ (List.get_mem _ j))
      (fun j => compileEpoch rate next v n ((next x).get j)) (v x) t
    simp_rw [ih] at he
    rw [backward]
    convert he using 2
    funext i
    rw [compileEpoch]

theorem depth (h : ∀ x y, y ∈ next x → rate y < rate x)
    (v : A → ℝ) (n k : ℕ) (x : A) (hx : rate x ≤ n) (t : ℝ) :
    backward rate next v (n+k) x t = backward rate next v n x t := by
  induction n generalizing x t with
  | zero =>
    have h₀ : next x = [] := by
      by_contra hh
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hh
      exact (Nat.not_lt_zero _) ((h x y hy).trans_le hx)
    cases k <;> simp [backward,h₀]
  | succ n ih =>
    rw [Nat.succ_add,backward,backward]
    have he (j : Fin (next x).length) (u : ℝ) :
        backward rate next v (n+k) ((next x).get j) u =
          backward rate next v n ((next x).get j) u :=
      ih _ (Nat.le_of_lt_succ ((h x _ (List.get_mem _ j)).trans_le hx)) _
    simp_rw [he]

theorem merger_rate (a b c : ℕ) (hb : 0 < b) (h : a = b+1) :
    c + b.choose 2 < c + a.choose 2 := by
  rw [h,Nat.choose_succ_succ,Nat.choose_one_right]
  exact Nat.add_lt_add_left (Nat.lt_add_of_pos_left hb) c

end CalibratedDates
