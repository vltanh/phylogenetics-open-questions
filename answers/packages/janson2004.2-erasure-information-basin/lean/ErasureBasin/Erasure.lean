import ErasureBasin.Experiments

noncomputable section
open scoped BigOperators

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

theorem pairTV_nonneg {π : Prior I} (E : Experiment π X) (i j : I) :
    0 ≤ pairTV E i j := by
  apply div_nonneg _ (by norm_num)
  exact avg_nonneg _ _ E.mass_nonneg (fun _ => abs_nonneg _)

/-- Pairwise total variation between conditional observation laws is controlled by
the same information quantity, with a concrete constant. -/
theorem pairTV_square_le {π : Prior I} {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) (E : Experiment π X) (i j : I) :
    (pairTV E i j)^2 ≤ L * information E := by
  have hC := weighted_cauchy E.mass
    (fun x => |E.density x i-E.density x j|) (fun _ => 1) E.mass_nonneg
  have hC' : (avg E.mass (fun x => |E.density x i-E.density x j|))^2 ≤
      avg E.mass (fun x => (E.density x i-E.density x j)^2) := by
    simpa [inner, energy, avg, E.mass_total, sq_abs] using hC
  have hp : avg E.mass (fun x => (E.density x i-E.density x j)^2) ≤
      4*L*information E := by
    calc
      _ ≤ avg E.mass (fun x => (4*L)*energy π.weight (deviation E x)) := by
        apply avg_mono _ _ _ E.mass_nonneg
        intro x
        have hi := square_coordinate_le hL hbound (deviation E x) i
        have hj := square_coordinate_le hL hbound (deviation E x) j
        have hsq := sq_nonneg (deviation E x i + deviation E x j)
        dsimp [deviation] at hi hj hsq ⊢
        nlinarith
      _ = 4*L*information E := by rw [avg_const_mul]; rfl
  unfold pairTV
  nlinarith

end ErasureBasin
