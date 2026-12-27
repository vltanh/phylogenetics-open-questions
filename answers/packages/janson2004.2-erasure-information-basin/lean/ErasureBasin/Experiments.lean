import ErasureBasin.Tensor

noncomputable section
open scoped BigOperators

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
  · constructor
    · intro i
      simp [jointDensity, hz]
    · change avg π.weight (fun i => jointDensity π.weight f g i) = 1
      simp_rw [jointDensity, if_pos hz, avg_const, π.total, one_mul]
  · have hzn : 0 ≤ inner π.weight f g := by
      rw [inner_eq_avg]
      exact avg_nonneg _ _ (fun i => (π.positive i).le)
        (fun i => mul_nonneg (hf.1 i) (hg.1 i))
    constructor
    · intro i
      simpa [jointDensity, hz] using div_nonneg (mul_nonneg (hf.1 i) (hg.1 i)) hzn
    · change avg π.weight (fun i => jointDensity π.weight f g i) = 1
      simp_rw [jointDensity, if_neg hz, avg_div_const]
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
  dsimp only
  rw [jointPoint_eq_weighted_energy (E.density_valid x) (F.density_valid y)]
  have hdev : deviation (combine E F) (x, y) =
      (fun i => jointDensity π.weight (E.density x) (F.density y) i - 1) := rfl
  rw [hdev]
  simp only [combine]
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
  change avg π.weight (fun i => E.density x i - 1) = 0
  rw [avg_sub, (E.density_valid x).2, avg_const, π.total, one_mul, sub_self]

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

theorem tensorPower_factor {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) (E : Experiment π X) (n : ℕ) :
    1 + tensorConstant L * information (tensorPower E n) ≤
      (1 + tensorConstant L * information E)^n := by
  have hC : 0 ≤ tensorConstant L := by unfold tensorConstant; positivity
  have hD := information_nonneg E
  induction n with
  | zero =>
    change 1 + tensorConstant L * information (trivialExperiment π) ≤ 1
    rw [information_trivial]
    simp
  | succ n ih =>
    have ht := tensorization hL hbound E (tensorPower E n)
    rw [← information_combine] at ht
    change 1 + tensorConstant L*information (combine E (tensorPower E n)) ≤ _
    calc
      _ ≤ (1+tensorConstant L*information E)*
          (1+tensorConstant L*information (tensorPower E n)) := by
        nlinarith [mul_le_mul_of_nonneg_left ht hC]
      _ ≤ (1+tensorConstant L*information E)*(1+tensorConstant L*information E)^n :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1+tensorConstant L*information E)^(n+1) := by rw [pow_succ]; ring

end ErasureBasin
