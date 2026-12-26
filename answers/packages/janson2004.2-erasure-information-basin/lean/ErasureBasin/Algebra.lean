import ErasureBasin.Defs

noncomputable section
open scoped BigOperators

namespace ErasureBasin

variable {I X : Type*} [Fintype I] [Fintype X]

@[simp] theorem avg_add (w f g : X → ℝ) :
    avg w (fun x => f x + g x) = avg w f + avg w g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

@[simp] theorem avg_sub (w f g : X → ℝ) :
    avg w (fun x => f x - g x) = avg w f - avg w g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem avg_const_mul (w f : X → ℝ) (a : ℝ) :
    avg w (fun x => a * f x) = a * avg w f := by
  simp [avg, Finset.mul_sum, mul_left_comm, mul_assoc]

@[simp] theorem avg_mul_const (w f : X → ℝ) (a : ℝ) :
    avg w (fun x => f x * a) = avg w f * a := by
  simp [avg, Finset.sum_mul, mul_assoc]

@[simp] theorem avg_const (w : X → ℝ) (a : ℝ) :
    avg w (fun _ => a) = (∑ x, w x) * a := by
  simp [avg, Finset.sum_mul]

theorem avg_nonneg (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg w f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (hf x))

theorem avg_mono (w f g : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ g x) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x))

theorem inner_comm (π u v : I → ℝ) : inner π u v = inner π v u := by
  unfold inner
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem inner_eq_avg (π u v : I → ℝ) :
    inner π u v = avg π (fun i => u i * v i) := by
  simp [inner, avg, mul_assoc]

theorem energy_nonneg (π u : I → ℝ) (hπ : ∀ i, 0 ≤ π i) : 0 ≤ energy π u :=
  avg_nonneg π _ hπ (fun _ => sq_nonneg _)

theorem weighted_cauchy (π u v : I → ℝ) (hπ : ∀ i, 0 ≤ π i) :
    (inner π u v) ^ 2 ≤ energy π u * energy π v := by
  simpa [inner, energy, avg] using
    (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun i => π i * u i * v i)
      (f := fun i => π i * (u i) ^ 2)
      (g := fun i => π i * (v i) ^ 2)
      (fun i _ => mul_nonneg (hπ i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hπ i) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring)))

theorem coordinate_energy_le (π u : I → ℝ) (hπ : ∀ i, 0 ≤ π i) (i : I) :
    π i * (u i) ^ 2 ≤ energy π u := by
  classical
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (hπ j) (sq_nonneg _)) (Finset.mem_univ i)

theorem square_coordinate_le {π : Prior I} {L : ℝ}
    (hL : 0 ≤ L) (hbound : ∀ i, 1 ≤ L * π.weight i) (u : I → ℝ) (i : I) :
    (u i) ^ 2 ≤ L * energy π.weight u := by
  have h := coordinate_energy_le π.weight u (fun j => (π.positive j).le) i
  calc
    (u i) ^ 2 ≤ (L * π.weight i) * (u i) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg (u i))
    _ ≤ L * energy π.weight u := by nlinarith [mul_le_mul_of_nonneg_left h hL]

theorem density_le {π : Prior I} {L : ℝ} (hbound : ∀ i, 1 ≤ L * π.weight i)
    {f : I → ℝ} (hf : IsDensity π.weight f) (i : I) : f i ≤ L := by
  classical
  have h : π.weight i * f i ≤ 1 := by
    rw [← hf.2]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (π.positive j).le (hf.1 j)) (Finset.mem_univ i)
  have hmul : π.weight i * f i ≤ π.weight i * L := by
    nlinarith [hbound i]
  exact le_of_mul_le_mul_left hmul (π.positive i)

theorem deviation_bounds {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) {f : I → ℝ} (hf : IsDensity π.weight f) :
    (∀ i, |f i - 1| ≤ L) ∧ avg π.weight (fun i => f i - 1) = 0 := by
  constructor
  · intro i
    have hfi := hf.1 i
    have hfL := density_le hbound hf i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [avg_sub, avg_const, π.total, one_mul, hf.2, sub_self]

theorem fourth_le_product {π : Prior I} {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) (u v : I → ℝ) :
    energy π.weight (fun i => u i * v i) ≤
      L * energy π.weight u * energy π.weight v := by
  calc
    energy π.weight (fun i => u i * v i)
      ≤ avg π.weight (fun i => (L * energy π.weight u) * (v i) ^ 2) := by
        apply avg_mono π.weight _ _ (fun i => (π.positive i).le)
        intro i
        simpa [mul_pow] using mul_le_mul_of_nonneg_right
          (square_coordinate_le hL hbound u i) (sq_nonneg (v i))
    _ = L * energy π.weight u * energy π.weight v := by
      rw [avg_const_mul]
      rfl

theorem fourth_le_bound {π : Prior I} {L : ℝ} (hL : 0 ≤ L)
    (u v : I → ℝ) (hu : ∀ i, |u i| ≤ L) :
    energy π.weight (fun i => u i * v i) ≤ L ^ 2 * energy π.weight v := by
  calc
    energy π.weight (fun i => u i * v i)
      ≤ avg π.weight (fun i => L ^ 2 * (v i) ^ 2) := by
        apply avg_mono π.weight _ _ (fun i => (π.positive i).le)
        intro i
        have hui : (u i) ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by
          simpa [abs_of_nonneg hL] using hu i)
        simpa [mul_pow] using mul_le_mul_of_nonneg_right hui (sq_nonneg (v i))
    _ = L ^ 2 * energy π.weight v := by rw [avg_const_mul]; rfl

theorem cross_cubic_bound {π : Prior I} {L : ℝ} (hL : 0 ≤ L)
    (u v : I → ℝ) (hu : ∀ i, |u i| ≤ L) :
    |inner π.weight u v * inner π.weight (fun i => (u i) ^ 2) v| ≤
      L * energy π.weight u * energy π.weight v := by
  let A := energy π.weight u
  let B := energy π.weight v
  let c := inner π.weight u v
  let d := inner π.weight (fun i => (u i) ^ 2) v
  have hA : 0 ≤ A := energy_nonneg _ _ (fun i => (π.positive i).le)
  have hB : 0 ≤ B := energy_nonneg _ _ (fun i => (π.positive i).le)
  have hc : c ^ 2 ≤ A * B := weighted_cauchy _ _ _ (fun i => (π.positive i).le)
  have hd0 : d = inner π.weight u (fun i => u i * v i) := by
    unfold d inner
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hd : d ^ 2 ≤ L ^ 2 * (A * B) := by
    rw [hd0]
    calc
      _ ≤ A * energy π.weight (fun i => u i * v i) :=
        weighted_cauchy _ _ _ (fun i => (π.positive i).le)
      _ ≤ A * (L ^ 2 * B) :=
        mul_le_mul_of_nonneg_left (fourth_le_bound hL u v hu) hA
      _ = L ^ 2 * (A * B) := by ring
  have hsq : (c * d) ^ 2 ≤ (L * A * B) ^ 2 := by
    calc
      (c * d) ^ 2 = c ^ 2 * d ^ 2 := mul_pow _ _ _
      _ ≤ (A * B) * (L ^ 2 * (A * B)) :=
        mul_le_mul hc hd (sq_nonneg _) (mul_nonneg hA hB)
      _ = (L * A * B) ^ 2 := by ring
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hL hA) hB)

theorem variance_formula (π : Prior I) (p : I → ℝ) :
    energy π.weight (fun i => p i - avg π.weight p) =
      energy π.weight p - (avg π.weight p) ^ 2 := by
  have hfun : (fun i => (p i - avg π.weight p) ^ 2) =
      (fun i => (p i) ^ 2 - (2 * avg π.weight p) * p i + (avg π.weight p) ^ 2) := by
    funext i
    ring
  unfold energy
  rw [hfun]
  simp only [avg_add, avg_sub, avg_const_mul, avg_const, π.total, one_mul]
  ring

theorem product_density_bounds {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) {f g : I → ℝ}
    (hf : IsDensity π.weight f) (hg : IsDensity π.weight g) :
    0 ≤ inner π.weight f g ∧
    0 ≤ jointPoint π.weight f g ∧
    jointPoint π.weight f g ≤ L ^ 2 ∧
    inner π.weight f g * jointPoint π.weight f g =
      energy π.weight (fun i => f i * g i - inner π.weight f g) := by
  let p : I → ℝ := fun i => f i * g i
  let z := avg π.weight p
  let N := energy π.weight (fun i => p i - z)
  have hp : ∀ i, 0 ≤ p i := fun i => mul_nonneg (hf.1 i) (hg.1 i)
  have hpL : ∀ i, p i ≤ L ^ 2 := by
    intro i
    simpa [p, pow_two] using mul_le_mul (density_le hbound hf i)
      (density_le hbound hg i) (hg.1 i) (by linarith : 0 ≤ L)
  have hz : 0 ≤ z := avg_nonneg _ _ (fun i => (π.positive i).le) hp
  have hN : 0 ≤ N := energy_nonneg _ _ (fun i => (π.positive i).le)
  have hsecond : energy π.weight p ≤ L ^ 2 * z := by
    calc
      _ ≤ avg π.weight (fun i => L ^ 2 * p i) := by
        apply avg_mono _ _ _ (fun i => (π.positive i).le)
        intro i
        nlinarith [hp i, hpL i]
      _ = L ^ 2 * z := by rw [avg_const_mul]
  have hvar : N = energy π.weight p - z ^ 2 := variance_formula π p
  have hNz : N ≤ L ^ 2 * z := by nlinarith [sq_nonneg z]
  have hinner : inner π.weight f g = z := inner_eq_avg _ _ _
  simp only [jointPoint, hinner]
  change 0 ≤ z ∧ 0 ≤ N / z ∧ N / z ≤ L ^ 2 ∧ z * (N / z) = N
  refine ⟨hz, div_nonneg hN hz, ?_, ?_⟩
  · by_cases hz0 : z = 0
    · simp [hz0, sq_nonneg]
    · exact (div_le_iff₀ (lt_of_le_of_ne hz (Ne.symm hz0))).mpr (by nlinarith)
  · by_cases hz0 : z = 0
    · have hN0 : N = 0 := by nlinarith
      simp [hz0, hN0]
    · field_simp [hz0]

/-- The elementary scalar step that avoids division by a small or zero normalizer. -/
theorem scalar_tensor_bound (L A B c d e v h : ℝ)
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : -1 ≤ c) (hcv : c ^ 2 ≤ v) (hcAB : c ^ 2 ≤ A * B)
    (hv : v ≤ L * A * B) (hcd : |c * d| ≤ L * A * B)
    (hce : |c * e| ≤ L * A * B) (hh : h ≤ L ^ 2)
    (hnorm : (1 + c) * h = A + B + 2*c + 2*d + 2*e + v - c^2) :
    h ≤ A + B + 2*c + 2*d + 2*e - c*(A+B) + tensorConstant L * A * B := by
  let N := A + B + 2*c + 2*d + 2*e + v - c^2
  have hid : h = N - c*N + c^2*h := by
    dsimp [N]
    nlinarith [congrArg (fun t : ℝ => (1-c)*t) hnorm]
  have hterm : (1-c)*(v-c^2) ≤ 2*v := by
    have : (1-c)*(v-c^2) ≤ 2*(v-c^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [sq_nonneg c]
  have hlast : c^2*h ≤ L^2*(A*B) := by
    calc
      _ ≤ c^2*L^2 := mul_le_mul_of_nonneg_left hh (sq_nonneg c)
      _ ≤ (A*B)*L^2 := mul_le_mul_of_nonneg_right hcAB (sq_nonneg L)
      _ = L^2*(A*B) := by ring
  have hcd' := (abs_le.mp hcd).1
  have hce' := (abs_le.mp hce).1
  have hbase : h ≤ A+B+2*c+2*d+2*e-c*(A+B) + (L^2+6*L)*(A*B) := by
    dsimp [N] at hid
    nlinarith [sq_nonneg c]
  have hconst : L^2+6*L ≤ 7*L^2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hconst (mul_nonneg hA hB)
  unfold tensorConstant
  nlinarith

theorem pointwise_tensor_bound {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) {f g : I → ℝ}
    (hf : IsDensity π.weight f) (hg : IsDensity π.weight g) :
    let u : I → ℝ := fun i => f i - 1
    let v : I → ℝ := fun i => g i - 1
    let A := energy π.weight u
    let B := energy π.weight v
    let c := inner π.weight u v
    let d := inner π.weight (fun i => (u i)^2) v
    let e := inner π.weight u (fun i => (v i)^2)
    jointPoint π.weight f g ≤
      A+B+2*c+2*d+2*e-c*(A+B) + tensorConstant L*A*B := by
  dsimp only
  let u : I → ℝ := fun i => f i - 1
  let v : I → ℝ := fun i => g i - 1
  let A := energy π.weight u
  let B := energy π.weight v
  let c := inner π.weight u v
  let d := inner π.weight (fun i => (u i)^2) v
  let e := inner π.weight u (fun i => (v i)^2)
  let V := energy π.weight (fun i => u i * v i)
  have hLn : 0 ≤ L := by linarith
  have hu := deviation_bounds hL hbound hf
  have hv := deviation_bounds hL hbound hg
  have hz : inner π.weight f g = 1 + c := by
    rw [inner_eq_avg]
    have heq : (fun i => f i*g i) = (fun i => 1 + u i + v i + u i*v i) := by
      funext i
      dsimp [u, v]
      ring
    rw [heq]
    simp only [avg_add, avg_const, π.total, mul_one]
    rw [show avg π.weight u = 0 from hu.2, show avg π.weight v = 0 from hv.2]
    rw [← inner_eq_avg]
    dsimp [c]
    ring
  have hN : energy π.weight (fun i => f i*g i - inner π.weight f g) =
      A+B+2*c+2*d+2*e+V-c^2 := by
    rw [hz]
    unfold energy
    have heq : (fun i => (f i*g i-(1+c))^2) = (fun i =>
        (u i)^2 + (v i)^2 + 2*(u i*v i) + 2*((u i)^2*v i) +
        2*(u i*(v i)^2) + (u i*v i)^2 - (2*c)*u i - (2*c)*v i -
        (2*c)*(u i*v i) + c^2) := by
      funext i
      dsimp [u, v]
      ring
    rw [heq]
    simp only [avg_add, avg_sub, avg_const_mul, avg_const, π.total, one_mul]
    rw [show avg π.weight u = 0 from hu.2, show avg π.weight v = 0 from hv.2]
    simp only [← inner_eq_avg]
    dsimp [A, B, c, d, e, V, energy]
    simp only [inner_eq_avg]
    ring
  have hp := product_density_bounds hL hbound hf hg
  have hcV : c^2 ≤ V := by
    have h := weighted_cauchy π.weight (fun i => u i*v i) (fun _ => 1)
      (fun i => (π.positive i).le)
    simpa [inner, energy, avg, π.total, c, V, mul_assoc] using h
  apply scalar_tensor_bound L A B c d e V (jointPoint π.weight f g) hL
    (energy_nonneg _ _ (fun i => (π.positive i).le))
    (energy_nonneg _ _ (fun i => (π.positive i).le))
    (by linarith [hp.1]) hcV
    (weighted_cauchy _ _ _ (fun i => (π.positive i).le))
    (fourth_le_product hLn hbound u v)
    (cross_cubic_bound hLn u v hu.1)
    (by simpa [A, B, c, e, inner_comm, mul_comm, mul_left_comm, mul_assoc] using
      (cross_cubic_bound (π := π) hLn v u hv.1))
    hp.2.2.1
  rw [← hz, hp.2.2.2, hN]

end ErasureBasin
