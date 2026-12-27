module

public import NonclockCovariance.Defs

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace NonclockCovariance

private theorem nucleotide_double (g : Nucleotide) : g + g = 0 := by
  have all : ∀ a : Nucleotide, a + a = 0 := by decide +kernel
  exact all g

private theorem sum_pairMark {n : ℕ} (seg : Segment n) (p : LeafPair n)
    (g : Nucleotide) :
    ∑ i ∈ seg.descendants, pairMark p g i = if onPath seg p then g else 0 := by
  classical
  have split (i : Fin n) :
      pairMark p g i = (if i = p.left then g else 0) + (if i = p.right then g else 0) := by
    by_cases hl : i = p.left
    · subst i
      simp [pairMark, p.distinct]
    · simp [pairMark, hl]
  simp_rw [split, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hl : p.left ∈ seg.descendants <;>
    by_cases hr : p.right ∈ seg.descendants <;>
    simp [onPath, hl, hr, nucleotide_double]

private theorem first_nonzero : firstChar ≠ 0 := by decide +kernel
private theorem second_nonzero : secondChar ≠ 0 := by decide +kernel
private theorem mixed_nonzero : firstChar + secondChar ≠ 0 := by decide +kernel

private theorem contributes_pair {n : ℕ} (seg : Segment n) (p : LeafPair n)
    (g : Nucleotide) (hne : g ≠ 0) :
    contributes seg (pairMark p g) = if onPath seg p then seg.duration * seg.decay else 0 := by
  classical
  unfold contributes
  rw [sum_pairMark]
  by_cases h : onPath seg p <;> simp [h, hne]

private theorem contributes_joint {n : ℕ} (seg : Segment n) (p q : LeafPair n)
    (a b : Nucleotide) (ha : a ≠ 0) (hb : b ≠ 0) :
    contributes seg (addMarks (pairMark p a) (pairMark q b)) =
      (if onPath seg p then seg.duration * seg.decay else 0) +
      (if onPath seg q then seg.duration * seg.decay else 0) -
      (if a + b = 0 then 2 else 1) *
        (if onPath seg p ∧ onPath seg q then seg.duration * seg.decay else 0) := by
  classical
  unfold contributes addMarks
  rw [Finset.sum_add_distrib, sum_pairMark, sum_pairMark]
  by_cases hp : onPath seg p <;> by_cases hq : onPath seg q <;>
    by_cases hab : a + b = 0 <;> simp [hp, hq, hab, ha, hb]
  ring

/-- Equation (2) for a single pair of nonzero equal marks. -/
theorem single_pair_attenuation {n : ℕ} (gene : Genealogy n) (p : LeafPair n)
    (mark : Nucleotide) (hne : mark ≠ 0) :
    attenuation gene [pairMark p mark] = Real.exp (-length gene p) := by
  classical
  simp only [attenuation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, contributes_pair _ _ _ hne]
  rfl

/-- The three joint JC rewards before integrating over the genealogy. -/
theorem joint_attenuations {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) :
    let u := pairMark p firstChar
    let v := pairMark q firstChar
    let w := pairMark q secondChar
    attenuation gene [u, v] = Real.exp (-length gene p - length gene q) ∧
    attenuation gene [addMarks u v] =
      Real.exp (-length gene p - length gene q + 2 * overlap gene p q) ∧
    attenuation gene [addMarks u w] =
      Real.exp (-length gene p - length gene q + overlap gene p q) := by
  classical
  have separate :
      (gene.map fun seg =>
        contributes seg (pairMark p firstChar) + contributes seg (pairMark q firstChar)).sum =
      length gene p + length gene q := by
    induction gene with
    | nil => simp [length]
    | cons seg rest ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        simp only [length, List.map_cons, List.sum_cons]
        rw [contributes_pair _ _ _ first_nonzero, contributes_pair _ _ _ first_nonzero, ih]
        unfold length
        ring
  have joint (a b : Nucleotide) (ha : a ≠ 0) (hb : b ≠ 0) :
      (gene.map fun seg => contributes seg (addMarks (pairMark p a) (pairMark q b))).sum =
      length gene p + length gene q - (if a + b = 0 then 2 else 1) * overlap gene p q := by
    clear separate
    induction gene with
    | nil => simp [length, overlap]
    | cons seg rest ih =>
        simp only [List.map_cons, List.sum_cons, contributes_joint seg p q a b ha hb, ih]
        simp only [length, overlap, List.map_cons, List.sum_cons]
        ring
  simp only [attenuation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    separate, joint firstChar firstChar first_nonzero first_nonzero,
    joint firstChar secondChar first_nonzero second_nonzero,
    nucleotide_double, ite_true, mixed_nonzero, ite_false, one_mul]
  constructor
  · congr 1
    ring
  constructor <;> congr 1 <;> ring

/-- The exact covariance of equal-sized independent loci with linked sites. -/
theorem locus_covariance (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (meanI meanJ sameSite sameGene : ℝ) :
    averageCovariance m k meanI meanJ sameSite sameGene =
      (sameGene - meanI * meanJ) / (m : ℝ) +
      (sameSite - sameGene) / ((m : ℝ) * (k : ℝ)) := by
  classical
  let product := meanI * meanJ
  have split (i j : Fin m) (h l : Fin k) :
      (if i = j then if h = l then sameSite else sameGene else product) =
      product + (if i = j then sameGene - product else 0) +
        (if i = j then if h = l then sameSite - sameGene else 0 else 0) := by
    by_cases hij : i = j <;> by_cases hhl : h = l <;> simp [hij, hhl]
  have mne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have kne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  change (∑ i : Fin m, ∑ j : Fin m, ∑ h : Fin k, ∑ l : Fin k,
      if i = j then if h = l then sameSite else sameGene else product) /
      ((m : ℝ) * (k : ℝ)) ^ 2 - product = _
  simp_rw [split, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The finite-epoch operator satisfies the killed jump-generator ODE. -/
theorem finite_epoch_ode {ι : Type} [Fintype ι] [DecidableEq ι]
    (epoch : Epoch ι) (far : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => epochOperator epoch s far i)
      ((epoch.generator.mulVec (epochOperator epoch t far)) i) t := by
  classical
  let coord : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    ∑ j, far j • Matrix.entryLinearMap ℝ ℝ i j
  have coord_apply (M : Matrix ι ι ℝ) : coord M = M.mulVec far i := by
    simp only [coord, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm (far j) (M i j)
  let coordCL : Matrix ι ι ℝ →L[ℝ] ℝ := coord.toContinuousLinearMap
  have wrapped := coordCL.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' epoch.generator t)
  change HasDerivAt
    (fun s : ℝ => coord (NormedSpace.exp (s • epoch.generator)))
    (coord (epoch.generator * NormedSpace.exp (t • epoch.generator))) t at wrapped
  simpa only [coord_apply, Matrix.mulVec_mulVec, epochOperator] using wrapped

/-- The first exponential waiting time gives the ancestral equation (3). -/
theorem ancestral_waiting_time {ι : Type} [Fintype ι] [DecidableEq ι]
    (epoch : Epoch ι) (h : ι → ℝ) (i : ι)
    (positive : 0 < exitRate epoch i + epoch.reward i) :
    (∫ t : ℝ in Set.Ioi 0,
        Real.exp (-(exitRate epoch i + epoch.reward i) * t) *
        (∑ j, epoch.jump i j * h j)) =
      ancestralEquation epoch h i := by
  rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos positive)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  unfold ancestralEquation
  ring

/-- The within-locus conditional delta coefficient in equation (7). -/
theorem within_gene_delta {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) :
    deltaWithinGene gene p q =
      (Real.exp (2 * overlap gene p q) + 2 * Real.exp (overlap gene p q) - 3) / 3 := by
  have h (q : LeafPair n) :
      jacobian (conditionalMean gene q) = 4 / (3 * Real.exp (-length gene q)) := by
    unfold jacobian conditionalMean
    congr 1
    ring
  simp only [deltaWithinGene, h, covarianceConditional, sub_eq_add_neg, Real.exp_add]
  have hp := (Real.exp_pos (-length gene p)).ne'
  have hq := (Real.exp_pos (-length gene q)).ne'
  field_simp
  ring

/-- The last root waiting time gives the sharp integrability boundary. -/
theorem last_root_wait_integrable (r c : ℝ) (_hr : 0 ≤ r) (hc : 0 < c) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => c * Real.exp ((4 * r - c) * t)) (Set.Ioi 0) ↔ 4 * r < c := by
  constructor
  · intro hf
    by_contra! hn
    have bound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        c ≤ c * Real.exp ((4 * r - c) * t) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      calc
        c = c * 1 := by ring
        _ ≤ c * Real.exp ((4 * r - c) * t) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hn) ht')) hc.le
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => c) (Set.Ioi 0) :=
      hf.mono_nonneg MeasureTheory.aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ => hc.le) bound
    rw [MeasureTheory.integrableOn_const_iff, Real.volume_Ioi] at hconst
    rcases hconst with hz | hfin
    · exact hc.ne' (by simpa using hz)
    · exact lt_irrefl _ hfin
  · intro h
    exact (integrableOn_exp_mul_Ioi (sub_neg.mpr h) 0).const_mul c

end NonclockCovariance
