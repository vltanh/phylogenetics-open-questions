import Mathlib

/-! Standalone challenge. Four intentional target holes.
Shared finite constructions are copied from the library.
Source-audited draft; not compiled or kernel verified. -/

noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS AND CONSTRUCTIONS
namespace ErasureBasin

variable {I : Type*} [Fintype I]

def avg {X : Type*} [Fintype X] (w f : X → ℝ) : ℝ := ∑ x, w x * f x

def inner (π u v : I → ℝ) : ℝ := ∑ i, π i * u i * v i

def energy (π u : I → ℝ) : ℝ := avg π (fun i => (u i) ^ 2)

structure Prior (I : Type*) [Fintype I] where
  weight : I → ℝ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1

def IsDensity (π f : I → ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ avg π f = 1

structure Experiment (π : Prior I) (X : Type*) [Fintype X] where
  mass : X → ℝ
  mass_nonneg : ∀ x, 0 ≤ mass x
  mass_total : ∑ x, mass x = 1
  density : X → I → ℝ
  density_valid : ∀ x, IsDensity π.weight (density x)
  density_mean : ∀ i, avg mass (fun x => density x i) = 1

def deviation {π : Prior I} {X : Type*} [Fintype X]
    (E : Experiment π X) (x : X) (i : I) : ℝ := E.density x i - 1

def information {π : Prior I} {X : Type*} [Fintype X]
    (E : Experiment π X) : ℝ :=
  avg E.mass (fun x => energy π.weight (deviation E x))

def jointPoint (π f g : I → ℝ) : ℝ :=
  let z := inner π f g
  energy π (fun i => f i * g i - z) / z

def crossAvg {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (h : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * q y * h x y

def jointInformation {π : Prior I} {X Y : Type*} [Fintype X] [Fintype Y]
    (E : Experiment π X) (F : Experiment π Y) : ℝ :=
  crossAvg E.mass F.mass (fun x y => jointPoint π.weight (E.density x) (F.density y))

def pairTV {π : Prior I} {X : Type*} [Fintype X]
    (E : Experiment π X) (i j : I) : ℝ :=
  avg E.mass (fun x => |E.density x i-E.density x j|) / 2

def tensorConstant (L : ℝ) : ℝ := 7 * L ^ 2

/-! A one-edge contraction certificate is a concrete quadratic inequality for the transition
matrix, not a hypothesis about an unknown nonlinear tree recursion. -/

def act (M : I → I → ℝ) (u : I → ℝ) (i : I) : ℝ :=
  ∑ j, M i j * u j

def EnergyContraction (π : Prior I) (M : I → I → ℝ) (r : ℝ) : Prop :=
  ∀ u : I → ℝ, avg π.weight u = 0 →
    energy π.weight (act M u) ≤ r * energy π.weight u

end ErasureBasin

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
  exact (mul_le_mul_left (π.positive i)).mp hmul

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
      _ = L ^ 2 * z := by rw [avg_const_mul]; rfl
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

end ErasureBasin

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
  simp [crossAvg, avg, Finset.sum_mul, Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm]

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

end ErasureBasin

namespace ErasureBasin

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

@[simp] theorem avg_div_const (w f : X → ℝ) (a : ℝ) :
    avg w (fun x => f x / a) = avg w f / a := by
  simp [avg, Finset.sum_div, mul_div_assoc]

theorem energy_div (π u : I → ℝ) (a : ℝ) :
    energy π (fun i => u i / a) = energy π u / a^2 := by
  simp [energy, avg, div_pow, Finset.sum_div, mul_div_assoc]

theorem product_zero {π : Prior I} {f g : I → ℝ}
    (hf : IsDensity π.weight f) (hg : IsDensity π.weight g)
    (hz : inner π.weight f g = 0) (i : I) : f i*g i = 0 := by
  classical
  have hle : π.weight i*(f i*g i) ≤ 0 := by
    rw [← hz, inner_eq_avg]
    exact Finset.single_le_sum (fun j _ =>
      mul_nonneg (π.positive j).le (mul_nonneg (hf.1 j) (hg.1 j))) (Finset.mem_univ i)
  have hzero : π.weight i*(f i*g i) = 0 :=
    le_antisymm hle (mul_nonneg (π.positive i).le (mul_nonneg (hf.1 i) (hg.1 i)))
  exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (π.positive i))

def jointDensity (π f g : I → ℝ) (i : I) : ℝ :=
  if inner π f g = 0 then 1 else f i*g i / inner π f g

theorem jointDensity_valid {π : Prior I} {f g : I → ℝ}
    (hf : IsDensity π.weight f) (hg : IsDensity π.weight g) :
    IsDensity π.weight (jointDensity π.weight f g) := by
  classical
  by_cases hz : inner π.weight f g = 0
  · simp [jointDensity, hz, IsDensity, avg_const, π.total]
  · have hzn : 0 ≤ inner π.weight f g := by
      rw [inner_eq_avg]
      exact avg_nonneg _ _ (fun i => (π.positive i).le)
        (fun i => mul_nonneg (hf.1 i) (hg.1 i))
    constructor
    · intro i
      simpa [jointDensity, hz] using div_nonneg (mul_nonneg (hf.1 i) (hg.1 i)) hzn
    · simp only [jointDensity, hz, if_false, avg_div_const]
      rw [← inner_eq_avg, div_self hz]

theorem jointDensity_weight {π : Prior I} {f g : I → ℝ}
    (hf : IsDensity π.weight f) (hg : IsDensity π.weight g) (i : I) :
    inner π.weight f g * jointDensity π.weight f g i = f i*g i := by
  classical
  by_cases hz : inner π.weight f g = 0
  · simp [jointDensity, hz, product_zero hf hg hz i]
  · simp only [jointDensity, hz, if_false]
    field_simp [hz] <;> ring

def combine {π : Prior I} (E : Experiment π X) (F : Experiment π Y) :
    Experiment π (X × Y) where
  mass xy := E.mass xy.1 * F.mass xy.2 * inner π.weight (E.density xy.1) (F.density xy.2)
  mass_nonneg xy := mul_nonneg (mul_nonneg (E.mass_nonneg _) (F.mass_nonneg _))
    (by
      rw [inner_eq_avg]
      exact avg_nonneg _ _ (fun i => (π.positive i).le) (fun i =>
        mul_nonneg ((E.density_valid xy.1).1 i) ((F.density_valid xy.2).1 i)))
  mass_total := by
    rw [Fintype.sum_prod_type]
    change crossAvg E.mass F.mass (fun x y => inner π.weight (E.density x) (F.density y)) = 1
    rw [crossAvg_inner]
    simp [E.density_mean, F.density_mean, inner, π.total]
  density xy := jointDensity π.weight (E.density xy.1) (F.density xy.2)
  density_valid xy := jointDensity_valid (E.density_valid _) (F.density_valid _)
  density_mean i := by
    unfold avg
    rw [Fintype.sum_prod_type]
    calc
      _ = crossAvg E.mass F.mass (fun x y => E.density x i * F.density y i) := by
        unfold crossAvg
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [mul_assoc, jointDensity_weight (E.density_valid x) (F.density_valid y) i]
      _ = 1 := by
        rw [crossAvg_sep, E.density_mean, F.density_mean]
        norm_num

theorem jointPoint_eq_weighted_energy {π : Prior I} {f g : I → ℝ}
    (hf : IsDensity π.weight f) (hg : IsDensity π.weight g) :
    jointPoint π.weight f g = inner π.weight f g *
      energy π.weight (fun i => jointDensity π.weight f g i - 1) := by
  classical
  by_cases hz : inner π.weight f g = 0
  · simp [jointPoint, jointDensity, hz]
  · have hfun : (fun i => jointDensity π.weight f g i - 1) =
        (fun i => (f i*g i-inner π.weight f g)/inner π.weight f g) := by
      funext i
      simp only [jointDensity, hz, if_false]
      field_simp [hz] <;> ring
    rw [hfun, energy_div]
    unfold jointPoint
    field_simp [hz] <;> ring

theorem information_combine {π : Prior I} (E : Experiment π X) (F : Experiment π Y) :
    information (combine E F) = jointInformation E F := by
  unfold information avg
  rw [Fintype.sum_prod_type]
  unfold jointInformation crossAvg
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [jointPoint_eq_weighted_energy (E.density_valid x) (F.density_valid y)]
  simp only [combine, deviation]
  ring

structure StationaryKernel (π : Prior I) where
  value : I → I → ℝ
  nonneg : ∀ i j, 0 ≤ value i j
  row_total : ∀ i, ∑ j, value i j = 1
  stationary : ∀ j, ∑ i, π.weight i * value i j = π.weight j

theorem act_mean {π : Prior I} (M : StationaryKernel π) (u : I → ℝ) :
    avg π.weight (act M.value u) = avg π.weight u := by
  unfold avg act
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, M.stationary]

def alongEdge {π : Prior I} (M : StationaryKernel π) (E : Experiment π X) :
    Experiment π X where
  mass := E.mass
  mass_nonneg := E.mass_nonneg
  mass_total := E.mass_total
  density x := act M.value (E.density x)
  density_valid x := by
    constructor
    · intro i
      exact Finset.sum_nonneg (fun j _ =>
        mul_nonneg (M.nonneg i j) ((E.density_valid x).1 j))
    · rw [act_mean]
      exact (E.density_valid x).2
  density_mean i := by
    unfold avg act
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, M.value i j * avg E.mass (fun x => E.density x j) := by
        unfold avg
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 1 := by simp [E.density_mean, M.row_total]

theorem deviation_alongEdge {π : Prior I} (M : StationaryKernel π) (E : Experiment π X)
    (x : X) : deviation (alongEdge M E) x = act M.value (deviation E x) := by
  funext i
  simp [deviation, alongEdge, act, mul_sub, Finset.sum_sub_distrib, M.row_total]

theorem edge_contraction {π : Prior I} {r : ℝ} (M : StationaryKernel π)
    (hr : EnergyContraction π M.value r) (E : Experiment π X) :
    information (alongEdge M E) ≤ r * information E := by
  unfold information
  change avg E.mass (fun x => energy π.weight (deviation (alongEdge M E) x)) ≤ _
  rw [← avg_const_mul]
  apply avg_mono _ _ _ E.mass_nonneg
  intro x
  rw [deviation_alongEdge]
  apply hr
  simp only [deviation, avg_sub, avg_const, π.total, one_mul,
    (E.density_valid x).2, sub_self]

def trivialExperiment (π : Prior I) : Experiment π PUnit where
  mass _ := 1
  mass_nonneg _ := by norm_num
  mass_total := by simp
  density _ _ := 1
  density_valid _ := by simp [IsDensity, avg, π.total]
  density_mean _ := by simp [avg]

@[simp] theorem information_trivial (π : Prior I) : information (trivialExperiment π) = 0 := by
  simp [information, trivialExperiment, deviation, energy, avg]

def PowerObs (X : Type*) : ℕ → Type _
  | 0 => PUnit
  | n+1 => X × PowerObs X n

instance powerObsFintype (X : Type*) [Fintype X] : (n : ℕ) → Fintype (PowerObs X n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => @instFintypeProd X (PowerObs X n) _ (powerObsFintype X n)

def tensorPower {π : Prior I} (E : Experiment π X) :
    (n : ℕ) → Experiment π (PowerObs X n)
  | 0 => trivialExperiment π
  | n+1 => combine E (tensorPower E n)

end ErasureBasin

namespace ErasureBasin

variable {I X : Type*} [Fintype I] [Fintype X]

def revealDensity (π : Prior I) (j i : I) : ℝ := by
  classical
  exact if i = j then 1 / π.weight j else 0

theorem revealDensity_valid (π : Prior I) (j : I) :
    IsDensity π.weight (revealDensity π j) := by
  classical
  constructor
  · intro i
    unfold revealDensity
    split_ifs
    · exact le_of_lt (one_div_pos.mpr (π.positive j))
    · exact le_rfl
  · simp [avg, revealDensity, ne_of_gt (π.positive j)]

def erasureMass (π : Prior I) (t : ℝ) : Option I → ℝ
  | none => 1-t
  | some i => t*π.weight i

def erasureDensity (π : Prior I) : Option I → I → ℝ
  | none => fun _ => 1
  | some j => revealDensity π j

def erasureExperiment (π : Prior I) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Experiment π (Option I) where
  mass := erasureMass π t
  mass_nonneg x := by
    cases x with
    | none => exact sub_nonneg.mpr ht1
    | some i => exact mul_nonneg ht0 (π.positive i).le
  mass_total := by
    rw [Fintype.sum_option]
    simp [erasureMass, ← Finset.mul_sum, π.total]
  density := erasureDensity π
  density_valid x := by
    cases x with
    | none => simp [erasureDensity, IsDensity, avg, π.total]
    | some j => exact revealDensity_valid π j
  density_mean i := by
    classical
    unfold avg
    rw [Fintype.sum_option]
    simp [erasureMass, erasureDensity, revealDensity, ne_of_gt (π.positive i)]

theorem reveal_energy (π : Prior I) (j : I) :
    energy π.weight (fun i => revealDensity π j i - 1) = 1 / π.weight j - 1 := by
  classical
  have hv := variance_formula π (revealDensity π j)
  rw [(revealDensity_valid π j).2] at hv
  have hsq : energy π.weight (revealDensity π j) = 1 / π.weight j := by
    simp only [energy, avg, revealDensity]
    simp
    field_simp [ne_of_gt (π.positive j)]
  rw [hsq] at hv
  simpa using hv

theorem information_erasure (π : Prior I) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    information (erasureExperiment π t ht0 ht1) = t*((Fintype.card I : ℝ)-1) := by
  classical
  unfold information avg
  rw [Fintype.sum_option]
  change (1-t)*energy π.weight (fun _ : I => (1:ℝ)-1) +
    (∑ j, (t*π.weight j)*energy π.weight (fun i => revealDensity π j i-1)) = _
  have hzero : energy π.weight (fun _ : I => (1:ℝ)-1) = 0 := by simp [energy, avg]
  rw [hzero]
  simp only [mul_zero, zero_add, reveal_energy]
  calc
    _ = ∑ j, t*(1-π.weight j) := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp [ne_of_gt (π.positive j)] <;> ring
    _ = t*((Fintype.card I : ℝ)-1) := by
      simp [← Finset.mul_sum, Finset.sum_sub_distrib, π.total]

end ErasureBasin

namespace ErasureBasin

variable {I X : Type*} [Fintype I] [Fintype X]

def TreeObs (X : Type*) (b : ℕ) : ℕ → Type _
  | 0 => X
  | n+1 => PowerObs (TreeObs X b n) b

instance treeObsFintype (X : Type*) [Fintype X] (b : ℕ) :
    (n : ℕ) → Fintype (TreeObs X b n)
  | 0 => inferInstanceAs (Fintype X)
  | n+1 => @powerObsFintype (TreeObs X b n) (treeObsFintype X b n) b

/-- The actual finite broadcasting experiment: one Markov step on every child edge,
followed by conditionally independent child observations. -/
def treeExperiment {π : Prior I} (M : StationaryKernel π) (b : ℕ)
    (E : Experiment π X) : (n : ℕ) → Experiment π (TreeObs X b n)
  | 0 => E
  | n+1 => tensorPower (alongEdge M (treeExperiment M b E n)) b

end ErasureBasin
-- END SHARED DEFINITIONS AND CONSTRUCTIONS

namespace ErasureBasinChallenge

open ErasureBasin

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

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
  sorry

theorem tensorization {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i)
    (E : Experiment π X) (F : Experiment π Y) :
    jointInformation E F ≤ information E + information F +
      tensorConstant L * information E * information F := by
  sorry

theorem pairTV_square_le {π : Prior I} {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) (E : Experiment π X) (i j : I) :
    (pairTV E i j)^2 ≤ L * information E := by
  sorry

theorem erasure_broadcast_bound {π : Prior I} {L r δ γ t : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L*π.weight i) (hr0 : 0 ≤ r)
    (M : StationaryKernel π) (hr : EnergyContraction π M.value r)
    (b : ℕ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbasin : (b:ℝ)*r*(1+tensorConstant L*r*δ)^(b-1) ≤ γ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hstart : t*((Fintype.card I:ℝ)-1) ≤ δ)
    (n : ℕ) (i j : I) :
    information (treeExperiment M b (erasureExperiment π t ht0 ht1) n) ≤
      γ^n*t*((Fintype.card I:ℝ)-1) ∧
    (pairTV (treeExperiment M b (erasureExperiment π t ht0 ht1) n) i j)^2 ≤
      L*γ^n*t*((Fintype.card I:ℝ)-1) := by
  sorry

end ErasureBasinChallenge
