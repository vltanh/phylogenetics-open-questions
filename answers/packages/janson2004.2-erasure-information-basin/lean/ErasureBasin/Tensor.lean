import ErasureBasin.Algebra

noncomputable section
open scoped BigOperators

namespace ErasureBasin

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

theorem crossAvg_as_avg (p : X → ℝ) (q : Y → ℝ) (h : X → Y → ℝ) :
    crossAvg p q h = avg p (fun x => avg q (h x)) := by
  simp [crossAvg, avg, Finset.mul_sum, mul_assoc]

@[simp] theorem crossAvg_add (p : X → ℝ) (q : Y → ℝ) (f g : X → Y → ℝ) :
    crossAvg p q (fun x y => f x y + g x y) = crossAvg p q f + crossAvg p q g := by
  simp [crossAvg, mul_add, Finset.sum_add_distrib]

@[simp] theorem crossAvg_sub (p : X → ℝ) (q : Y → ℝ) (f g : X → Y → ℝ) :
    crossAvg p q (fun x y => f x y - g x y) = crossAvg p q f - crossAvg p q g := by
  simp [crossAvg, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem crossAvg_const_mul (p : X → ℝ) (q : Y → ℝ)
    (f : X → Y → ℝ) (a : ℝ) :
    crossAvg p q (fun x y => a*f x y) = a*crossAvg p q f := by
  simp [crossAvg, Finset.mul_sum, mul_left_comm, mul_assoc]

theorem crossAvg_sep (p a : X → ℝ) (q b : Y → ℝ) :
    crossAvg p q (fun x y => a x * b y) = avg p a * avg q b := by
  rw [crossAvg_as_avg]
  simp_rw [avg_const_mul]
  calc
    avg p (fun x => a x * avg q b) = avg p (fun x => avg q b * a x) := by
      congr 1
      funext x
      exact mul_comm _ _
    _ = avg p a * avg q b := by rw [avg_const_mul, mul_comm]

theorem crossAvg_left (p a : X → ℝ) (q : Y → ℝ) (hq : ∑ y, q y = 1) :
    crossAvg p q (fun x _ => a x) = avg p a := by
  have h := crossAvg_sep p a q (fun _ => 1)
  simpa [avg_const, hq] using h

theorem crossAvg_right (p : X → ℝ) (q b : Y → ℝ) (hp : ∑ x, p x = 1) :
    crossAvg p q (fun _ y => b y) = avg q b := by
  have h := crossAvg_sep p (fun _ => 1) q b
  simpa [avg_const, hp] using h

theorem avg_inner_right (π u : I → ℝ) (q : Y → ℝ) (v : Y → I → ℝ) :
    avg q (fun y => inner π u (v y)) = inner π u (fun i => avg q (fun y => v y i)) := by
  unfold avg inner
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem avg_inner_left (π v : I → ℝ) (p : X → ℝ) (u : X → I → ℝ) :
    avg p (fun x => inner π (u x) v) = inner π (fun i => avg p (fun x => u x i)) v := by
  calc
    _ = avg p (fun x => inner π v (u x)) := by
      congr 1
      funext x
      exact inner_comm _ _ _
    _ = inner π v (fun i => avg p (fun x => u x i)) := avg_inner_right _ _ _ _
    _ = _ := inner_comm _ _ _

theorem crossAvg_inner (π : I → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (u : X → I → ℝ) (v : Y → I → ℝ) :
    crossAvg p q (fun x y => inner π (u x) (v y)) =
      inner π (fun i => avg p (fun x => u x i)) (fun i => avg q (fun y => v y i)) := by
  rw [crossAvg_as_avg]
  simp_rw [avg_inner_right]
  exact avg_inner_left _ _ _ _

theorem crossAvg_inner_right_zero (π : I → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (u : X → I → ℝ) (v : Y → I → ℝ)
    (hv : ∀ i, avg q (fun y => v y i) = 0) :
    crossAvg p q (fun x y => inner π (u x) (v y)) = 0 := by
  rw [crossAvg_inner]
  simp [hv, inner]

theorem crossAvg_inner_left_zero (π : I → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (u : X → I → ℝ) (v : Y → I → ℝ)
    (hu : ∀ i, avg p (fun x => u x i) = 0) :
    crossAvg p q (fun x y => inner π (u x) (v y)) = 0 := by
  rw [crossAvg_inner]
  simp [hu, inner]

theorem crossAvg_inner_times_left_zero (π : I → ℝ) (p a : X → ℝ) (q : Y → ℝ)
    (u : X → I → ℝ) (v : Y → I → ℝ)
    (hv : ∀ i, avg q (fun y => v y i) = 0) :
    crossAvg p q (fun x y => inner π (u x) (v y) * a x) = 0 := by
  have h := crossAvg_inner_right_zero π (fun x => p x*a x) q u v hv
  calc
    _ = crossAvg (fun x => p x*a x) q (fun x y => inner π (u x) (v y)) := by
      unfold crossAvg
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = 0 := h

theorem crossAvg_inner_times_right_zero (π : I → ℝ) (p : X → ℝ) (q b : Y → ℝ)
    (u : X → I → ℝ) (v : Y → I → ℝ)
    (hu : ∀ i, avg p (fun x => u x i) = 0) :
    crossAvg p q (fun x y => inner π (u x) (v y) * b y) = 0 := by
  have h := crossAvg_inner_left_zero π p (fun y => q y*b y) u v hu
  calc
    _ = crossAvg p (fun y => q y*b y) (fun x y => inner π (u x) (v y)) := by
      unfold crossAvg
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = 0 := h

theorem deviation_mean_zero {π : Prior I} (E : Experiment π X) (i : I) :
    avg E.mass (fun x => deviation E x i) = 0 := by
  simp only [deviation, avg_sub, avg_const, E.mass_total, one_mul, E.density_mean, sub_self]

theorem information_nonneg {π : Prior I} (E : Experiment π X) :
    0 ≤ information E := by
  exact avg_nonneg _ _ E.mass_nonneg
    (fun x => energy_nonneg _ _ (fun i => (π.positive i).le))

/-- Global quadratic tensorization. Both experiments may have arbitrary zeros and
arbitrary finite observation alphabets. -/
theorem tensorization {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i)
    (E : Experiment π X) (F : Experiment π Y) :
    jointInformation E F ≤ information E + information F +
      tensorConstant L * information E * information F := by
  let u := deviation E
  let v := deviation F
  let A : X → ℝ := fun x => energy π.weight (u x)
  let B : Y → ℝ := fun y => energy π.weight (v y)
  let c : X → Y → ℝ := fun x y => inner π.weight (u x) (v y)
  let d : X → Y → ℝ := fun x y => inner π.weight (fun i => (u x i)^2) (v y)
  let e : X → Y → ℝ := fun x y => inner π.weight (u x) (fun i => (v y i)^2)
  have hu : ∀ i, avg E.mass (fun x => u x i) = 0 := deviation_mean_zero E
  have hv : ∀ i, avg F.mass (fun y => v y i) = 0 := deviation_mean_zero F
  have hc : crossAvg E.mass F.mass c = 0 :=
    crossAvg_inner_right_zero _ _ _ _ _ hv
  have hd : crossAvg E.mass F.mass d = 0 :=
    crossAvg_inner_right_zero _ _ _ _ _ hv
  have he : crossAvg E.mass F.mass e = 0 :=
    crossAvg_inner_left_zero _ _ _ _ _ hu
  have hcA : crossAvg E.mass F.mass (fun x y => c x y*A x) = 0 :=
    crossAvg_inner_times_left_zero _ _ _ _ _ _ hv
  have hcB : crossAvg E.mass F.mass (fun x y => c x y*B y) = 0 :=
    crossAvg_inner_times_right_zero _ _ _ _ _ _ hu
  calc
    jointInformation E F ≤ crossAvg E.mass F.mass (fun x y =>
        A x+B y+2*c x y+2*d x y+2*e x y-(c x y*A x+c x y*B y)+
          tensorConstant L*(A x*B y)) := by
      unfold jointInformation crossAvg
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (E.mass_nonneg x) (F.mass_nonneg y))
      have hpoint := pointwise_tensor_bound hL hbound (E.density_valid x) (F.density_valid y)
      change jointPoint π.weight (E.density x) (F.density y) ≤
        A x+B y+2*c x y+2*d x y+2*e x y-c x y*(A x+B y) +
          tensorConstant L*A x*B y at hpoint
      calc
        _ ≤ _ := hpoint
        _ = _ := by ring
    _ = information E + information F + tensorConstant L*information E*information F := by
      simp only [crossAvg_add, crossAvg_sub, crossAvg_const_mul, hc, hd, he, hcA, hcB,
        crossAvg_left E.mass A F.mass F.mass_total,
        crossAvg_right E.mass F.mass B E.mass_total,
        crossAvg_sep E.mass A F.mass B]
      change information E + information F + 2*0 + 2*0 + 2*0 - (0+0) +
        tensorConstant L*(information E*information F) = _
      ring

end ErasureBasin
