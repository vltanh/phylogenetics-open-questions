import NJError.Defs

/-! Reviewed proof draft. Elaboration and kernel verification have not been run. -/

namespace NJError
open scoped BigOperators Matrix
noncomputable section

theorem average_linear {α : Type} (r s : ℝ) (f g : α → ℝ) (a : NJError.Tree α) :
    average (fun i => r * f i + s * g i) a = r * average f a + s * average g a := by
  induction a with
  | leaf i => rfl
  | node a b ha hb => simp only [average, ha, hb]; ring

theorem mean_linear {α : Type} (r s : ℝ) (d e : α → α → ℝ) (a b : NJError.Tree α) :
    mean (fun i j => r * d i j + s * e i j) a b = r * mean d a b + s * mean e a b := by
  simp only [mean, average_linear]

theorem correction_linear {α : Type} (r s : ℝ) (d e : α → α → ℝ) (a : NJError.Tree α) :
    correction (fun i j => r * d i j + s * e i j) a =
      r * correction d a + s * correction e a := by
  cases a with
  | leaf i => simp [correction]
  | node a b => simp only [correction, mean_linear]; ring

theorem reduced_linear {α : Type} (r s : ℝ) (d e : α → α → ℝ) (a b : NJError.Tree α) :
    reduced (fun i j => r * d i j + s * e i j) a b =
      r * reduced d a b + s * reduced e a b := by
  simp only [reduced, mean_linear, correction_linear]
  ring

theorem nj_identity {α : Type} (d : α → α → ℝ) (a b c : NJError.Tree α) :
    reduced d (.node a b) c =
      (reduced d a c + reduced d b c - reduced d a b) / 2 := by
  simp only [reduced, correction, mean, average]
  ring

theorem average_bound {α : Type} (f : α → ℝ) (ε : ℝ)
    (h : ∀ i, |f i| ≤ ε) (t : NJError.Tree α) : |average f t| ≤ ε := by
  induction t with
  | leaf i => exact h i
  | node a b ha hb =>
    have htwo : |(2 : ℝ)| = 2 := by norm_num
    simp only [average, abs_div, htwo]
    have hh := abs_add_le (average f a) (average f b)
    linarith

theorem mean_bound {α : Type} (d : α → α → ℝ) (ε : ℝ)
    (h : ∀ i j, |d i j| ≤ ε) (a b : NJError.Tree α) : |mean d a b| ≤ ε := by
  exact average_bound _ ε (fun i => average_bound _ ε (h i) b) a

theorem correction_bound {α : Type} (d : α → α → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i j, |d i j| ≤ ε) (a : NJError.Tree α) :
    |correction d a| ≤ ε / 2 := by
  cases a with
  | leaf i => simp only [correction, abs_zero]; linarith
  | node a b =>
    have hm := mean_bound d ε h a b
    have htwo : |(2 : ℝ)| = 2 := by norm_num
    simp only [correction, abs_div, htwo]
    linarith

theorem nj_uniform_bound {α : Type} (d : α → α → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i j, |d i j| ≤ ε) (a b : NJError.Tree α) :
    |reduced d a b| ≤ 2 * ε := by
  have hm := mean_bound d ε h a b
  have ha := correction_bound d ε hε h a
  have hb := correction_bound d ε hε h b
  have h1 := abs_sub (mean d a b) (correction d a)
  have h2 := abs_sub (mean d a b - correction d a) (correction d b)
  dsimp [reduced]
  linarith

theorem mass_append (xs ys : List ℝ) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.cons_append, mass, ih]; ring

theorem energy_append (xs ys : List ℝ) : energy (xs ++ ys) = energy xs + energy ys := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih => simp only [List.cons_append, energy, ih]; ring

theorem absoluteMass_append (xs ys : List ℝ) :
    absoluteMass (xs ++ ys) = absoluteMass xs + absoluteMass ys := by
  induction xs with
  | nil => simp [absoluteMass]
  | cons x xs ih => simp only [List.cons_append, absoluteMass, ih]; ring

theorem mass_scale (r : ℝ) (xs : List ℝ) : mass (scale r xs) = r * mass xs := by
  induction xs with
  | nil => simp [scale, mass]
  | cons x xs ih => simp only [scale, mass, ih]; ring

theorem energy_scale (r : ℝ) (xs : List ℝ) :
    energy (scale r xs) = r ^ 2 * energy xs := by
  induction xs with
  | nil => simp [scale, energy]
  | cons x xs ih => simp only [scale, energy, ih]; ring

theorem absoluteMass_scale (r : ℝ) (xs : List ℝ) :
    absoluteMass (scale r xs) = |r| * absoluteMass xs := by
  induction xs with
  | nil => simp [scale, absoluteMass]
  | cons x xs ih => simp only [scale, absoluteMass, abs_mul, ih]; ring

theorem mass_cross (xs ys : List ℝ) : mass (cross xs ys) = mass xs * mass ys := by
  induction xs with
  | nil => simp [cross, mass]
  | cons x xs ih => simp only [cross, mass_append, mass_scale, ih, mass]; ring

theorem energy_cross (xs ys : List ℝ) : energy (cross xs ys) = energy xs * energy ys := by
  induction xs with
  | nil => simp [cross, energy]
  | cons x xs ih => simp only [cross, energy_append, energy_scale, ih, energy]; ring

theorem absoluteMass_cross (xs ys : List ℝ) :
    absoluteMass (cross xs ys) = absoluteMass xs * absoluteMass ys := by
  induction xs with
  | nil => simp [cross, absoluteMass]
  | cons x xs ih =>
    simp only [cross, absoluteMass_append, absoluteMass_scale, ih, absoluteMass]
    ring

theorem weights_mass (a : Shape) : mass (weights a) = 1 := by
  induction a with
  | leaf => norm_num [weights, mass]
  | node a b ha hb => simp [weights, mass_scale, mass_append, ha, hb]; norm_num

theorem weights_absoluteMass (a : Shape) : absoluteMass (weights a) = 1 := by
  induction a with
  | leaf => norm_num [weights, absoluteMass]
  | node a b ha hb =>
    rw [weights, absoluteMass_scale, absoluteMass_append, ha, hb]
    norm_num

theorem weights_energy (a : Shape) : energy (weights a) = q a := by
  induction a with
  | leaf => norm_num [weights, energy, q]
  | node a b ha hb =>
    rw [weights, energy_scale, energy_append, ha, hb]
    simp only [q]
    ring

theorem correction_absoluteMass (a : Shape) :
    absoluteMass (negativeCorrection a) = composite a / 2 := by
  cases a with
  | leaf => norm_num [negativeCorrection, absoluteMass, composite]
  | node a b =>
    rw [negativeCorrection, absoluteMass_scale, absoluteMass_cross,
      weights_absoluteMass, weights_absoluteMass]
    norm_num [composite]

theorem correction_energy (a : Shape) : energy (negativeCorrection a) = v a := by
  cases a with
  | leaf => rfl
  | node a b =>
    rw [negativeCorrection, energy_scale, energy_cross, weights_energy, weights_energy]
    simp only [v]
    ring

theorem coefficient_mass (a b : Shape) :
    absoluteMass (coefficients a b) = 1 + composite a / 2 + composite b / 2 := by
  simp only [coefficients, absoluteMass_append, absoluteMass_cross,
    weights_absoluteMass, correction_absoluteMass]
  ring

theorem coefficient_energy (a b : Shape) :
    energy (coefficients a b) = variance a b := by
  simp only [coefficients, energy_append, energy_cross, weights_energy,
    correction_energy, variance]

theorem absoluteMass_nonneg (cs : List ℝ) : 0 ≤ absoluteMass cs := by
  induction cs with
  | nil => norm_num [absoluteMass]
  | cons c cs ih => exact add_nonneg (abs_nonneg c) ih

theorem energy_nonneg (cs : List ℝ) : 0 ≤ energy cs := by
  induction cs with
  | nil => norm_num [energy]
  | cons c cs ih => exact add_nonneg (sq_nonneg c) ih

theorem q_bounds (a : Shape) : 0 ≤ q a ∧ q a ≤ 1 := by
  induction a with
  | leaf => norm_num [q]
  | node a b ha hb => dsimp [q]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem q_node_bound (a b : Shape) : q (.node a b) ≤ 1 / 2 := by
  have ha := (q_bounds a).2
  have hb := (q_bounds b).2
  dsimp [q]
  linarith

theorem v_bounds (a : Shape) : 0 ≤ v a ∧ v a ≤ 1 / 4 := by
  cases a with
  | leaf => norm_num [v]
  | node a b =>
    have ha := q_bounds a
    have hb := q_bounds b
    have hp := mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0 : ℝ) ≤ 1)
    have hn := mul_nonneg ha.1 hb.1
    dsimp [v]
    constructor <;> nlinarith

theorem variance_symmetric (a b : Shape) : variance a b = variance b a := by
  dsimp [variance]
  ring

theorem singleton_variance : variance .leaf .leaf = 1 := by
  norm_num [variance, q, v]

theorem cherry_leaf_variance : variance cherry .leaf = 3 / 4 := by
  norm_num [variance, cherry, q, v]

theorem variance_node_leaf_bound (a b : Shape) :
    variance (.node a b) .leaf ≤ 3 / 4 := by
  have hq := q_node_bound a b
  have hv := (v_bounds (.node a b)).2
  simpa [variance, q, v] using (show q (.node a b) + v (.node a b) ≤ 3 / 4 by linarith)

theorem variance_nodes_bound (a b c d : Shape) :
    variance (.node a b) (.node c d) ≤ 3 / 4 := by
  have hq1 := q_node_bound a b
  have hq2 := q_node_bound c d
  have hn := (q_bounds (.node c d)).1
  have hp := mul_le_mul hq1 hq2 hn (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hv1 := (v_bounds (.node a b)).2
  have hv2 := (v_bounds (.node c d)).2
  dsimp only [variance]
  nlinarith

theorem variance_bound (a d : Shape) (h : a ≠ .leaf ∨ d ≠ .leaf) :
    variance a d ≤ 3 / 4 := by
  cases a with
  | leaf =>
    cases d with
    | leaf => simp at h
    | node b c => rw [variance_symmetric]; exact variance_node_leaf_bound b c
  | node a b =>
    cases d with
    | leaf => exact variance_node_leaf_bound a b
    | node c d => exact variance_nodes_bound a b c d

theorem coefficient_mass_bound (a b : Shape) : absoluteMass (coefficients a b) ≤ 2 := by
  rw [coefficient_mass]
  cases a <;> cases b <;> norm_num [composite]

theorem dot_bound (cs : List ℝ) (f : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ i, |f i| ≤ ε) :
    |dot cs f| ≤ absoluteMass cs * ε := by
  induction cs generalizing f with
  | nil => simp [dot, absoluteMass]
  | cons c cs ih =>
    have ht := ih (fun i => f (i + 1)) (fun i => h (i + 1))
    have hh := abs_add_le (c * f 0) (dot cs (fun i => f (i + 1)))
    have hm := mul_le_mul_of_nonneg_left (h 0) (abs_nonneg c)
    rw [abs_mul] at hh
    dsimp [dot, absoluteMass]
    nlinarith

theorem noiseSign_bound (cs : List ℝ) (i : ℕ) : |noiseSign cs i| ≤ 1 := by
  induction cs generalizing i with
  | nil => norm_num [noiseSign]
  | cons c cs ih =>
    cases i with
    | zero => by_cases hc : 0 ≤ c <;> simp [noiseSign, hc]
    | succ i => exact ih i

theorem dot_noiseSign (cs : List ℝ) : dot cs (noiseSign cs) = absoluteMass cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [dot, noiseSign]
    rw [ih]
    by_cases hc : 0 ≤ c
    · simp [hc, absoluteMass, abs_of_nonneg hc]
    · simp [hc, absoluteMass, abs_of_neg (lt_of_not_ge hc)]

theorem infinity_sharp (a b : Shape) :
    (∀ i, |noiseSign (coefficients a b) i| ≤ 1) ∧
    dot (coefficients a b) (noiseSign (coefficients a b)) =
      1 + composite a / 2 + composite b / 2 := by
  exact ⟨noiseSign_bound _, (dot_noiseSign _).trans (coefficient_mass a b)⟩

theorem quadratic_bound (cs : List ℝ) (k : ℕ → ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (h : CovarianceBound k ρ) : quadratic cs k ≤ budget ρ cs := by
  induction cs generalizing k with
  | nil => simp [quadratic, budget, energy, absoluteMass]
  | cons c cs ih =>
    have ht : CovarianceBound (fun i j => k (i + 1) (j + 1)) ρ := by
      refine ⟨fun i => h.1 (i + 1), ?_⟩
      intro i j hij
      apply h.2 (i + 1) (j + 1)
      omega
    have hr := ih _ ht
    have hd := dot_bound cs (fun j => k 0 (j + 1)) ρ hρ
      (fun j => h.2 0 (j + 1) (by omega))
    have hdiag := mul_le_mul_of_nonneg_left (h.1 0) (sq_nonneg c)
    have hcross := le_abs_self (c * dot cs (fun j => k 0 (j + 1)))
    rw [abs_mul] at hcross
    have hprod := mul_le_mul_of_nonneg_left hd (abs_nonneg c)
    have hs : |c| ^ 2 = c ^ 2 := sq_abs c
    dsimp [quadratic, budget, energy, absoluteMass] at *
    nlinarith

theorem dot_zero (cs : List ℝ) : dot cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [dot, ih]

theorem quadratic_identity (cs : List ℝ) :
    quadratic cs (fun i j => if i = j then 1 else 0) = energy cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [quadratic, energy, dot_zero, ih]

theorem budget_bound (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a b : Shape) (h : a ≠ .leaf ∨ b ≠ .leaf) :
    budget ρ (coefficients a b) ≤ 3 / 4 + 13 * ρ / 4 := by
  have he := variance_bound a b h
  have hm := coefficient_mass_bound a b
  have hn := absoluteMass_nonneg (coefficients a b)
  have hs : absoluteMass (coefficients a b) ^ 2 ≤ 4 := by nlinarith
  have he' := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - ρ)
  have hs' := mul_le_mul_of_nonneg_left hs hρ
  dsimp [budget]
  rw [coefficient_energy]
  nlinarith

theorem cherry_exact (ρ : ℝ) :
    budget ρ (coefficients cherry cherry) = 3 / 4 + 13 * ρ / 4 := by
  rw [budget, coefficient_mass, coefficient_energy]
  norm_num [cherry, composite, variance, q, v]
  ring

theorem correlation_threshold (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ a b : Shape, a ≠ .leaf ∨ b ≠ .leaf →
      budget ρ (coefficients a b) ≤ 1) ↔ ρ ≤ 1 / 13 := by
  constructor
  · intro h
    have hc := h cherry cherry (Or.inl (by simp [cherry]))
    rw [cherry_exact] at hc
    linarith
  · intro h a b hab
    have hb := budget_bound ρ hρ hρ1 a b hab
    linarith

theorem witness_psd (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Fin 6 → ℝ) :
    0 ≤ witnessVariance ρ x := by
  dsimp [witnessVariance]
  have : 0 ≤ 1 - ρ := by linarith
  positivity

theorem witness_attains (ρ : ℝ) :
    witnessVariance ρ cherryVector = 3 / 4 + 13 * ρ / 4 := by
  norm_num [witnessVariance, cherryVector]
  ring

theorem witness_diagonal (ρ : ℝ) (i : Fin 6) : witnessKernel ρ i i = 1 := by
  by_cases hi : i.val < 4 <;> simp [witnessKernel, witnessSign, hi] <;> ring

theorem witness_offdiagonal (ρ : ℝ) (hρ : 0 ≤ ρ) (i j : Fin 6) (hij : i ≠ j) :
    |witnessKernel ρ i j| = ρ := by
  by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4 <;>
    simp [witnessKernel, witnessSign, hij, hi, hj, abs_of_nonneg hρ]

theorem witness_quadratic (ρ : ℝ) (x : Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, x i * x j * witnessKernel ρ i j) =
      witnessVariance ρ x := by
  simp [Fin.sum_univ_succ, witnessKernel, witnessSign, witnessVariance]
  ring

theorem balanced_q (n : ℕ) : q (balanced n) = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [balanced, q]
  | succ n ih => simp only [balanced, q, ih, pow_succ]; ring

theorem balanced_v (n : ℕ) :
    v (balanced (n + 1)) = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n / 4 := by
  simp only [balanced, v, balanced_q]

theorem balanced_pair_variance (n : ℕ) :
    variance (balanced (n + 1)) (balanced (n + 1)) =
      (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
  simp only [variance, balanced_q, balanced_v, pow_succ]
  ring

theorem comb_q (n : ℕ) : q (comb n) = 1 / 3 + (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [comb, q]
  | succ n ih => simp only [comb, q, ih, pow_succ]; ring

theorem comb_v (n : ℕ) :
    v (comb (n + 1)) = 1 / 12 + (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n := by
  simp only [comb, v, q, comb_q]
  ring

theorem comb_persistent (n : ℕ) : 5 / 12 ≤ variance (comb (n + 1)) .leaf := by
  rw [variance, comb_q, comb_v]
  have hn := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n
  have hn' := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (n + 1)
  simp only [q, v]
  nlinarith

theorem variance_change (a b d : Shape) :
    variance (.node a b) d - variance a d =
      ((q b - 3 * q a) * q d + q a * q b) / 4 - v a := by
  simp only [variance, q, v]
  ring

theorem dissipation_iff (a b d : Shape) :
    variance (.node a b) d ≤ variance a d ↔
      (q b - 3 * q a) * q d + q a * q b ≤ 4 * v a := by
  have h := variance_change a b d
  constructor <;> intro hh <;> linarith

theorem nonmonotone :
    variance (balanced 2) .leaf = 5 / 16 ∧
    variance (.node (balanced 2) .leaf) .leaf = 3 / 8 ∧
    variance (balanced 2) .leaf < variance (.node (balanced 2) .leaf) .leaf := by
  norm_num [variance, balanced, q, v]

theorem scale_append (r : ℝ) (xs ys : List ℝ) :
    scale r (xs ++ ys) = scale r xs ++ scale r ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, scale, ih]

theorem scale_scale (r s : ℝ) (xs : List ℝ) :
    scale r (scale s xs) = scale (r * s) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [scale, ih, mul_assoc]

theorem scale_one (xs : List ℝ) : scale 1 xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scale, ih]

theorem cross_append (xs ys zs : List ℝ) :
    cross (xs ++ ys) zs = cross xs zs ++ cross ys zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, cross, ih, List.append_assoc]

theorem cross_scale_left (r : ℝ) (xs ys : List ℝ) :
    cross (scale r xs) ys = scale r (cross xs ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [scale, cross, ih, scale_append, scale_scale]

theorem termValue_append (xs ys : List (ℝ × ℝ)) :
    termValue (xs ++ ys) = termValue xs + termValue ys := by
  induction xs with
  | nil => simp [termValue]
  | cons x xs ih => rcases x with ⟨c, z⟩; simp only [List.cons_append, termValue, ih]; ring

theorem termValue_scale (r : ℝ) (xs : List (ℝ × ℝ)) :
    termValue (termScale r xs) = r * termValue xs := by
  induction xs with
  | nil => simp [termScale, termValue]
  | cons x xs ih => rcases x with ⟨c, z⟩; simp only [termScale, termValue, ih]; ring

theorem termCoefficients_append (xs ys : List (ℝ × ℝ)) :
    termCoefficients (xs ++ ys) = termCoefficients xs ++ termCoefficients ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨c, z⟩; simp only [List.cons_append, termCoefficients, ih]

theorem termCoefficients_scale (r : ℝ) (xs : List (ℝ × ℝ)) :
    termCoefficients (termScale r xs) = scale r (termCoefficients xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨c, z⟩; simp only [termScale, termCoefficients, scale, ih]

theorem leafTerms_value {α : Type} (f : α → ℝ) (a : NJError.Tree α) :
    termValue (leafTerms f a) = average f a := by
  induction a with
  | leaf i => simp [leafTerms, termValue, average]
  | node a b ha hb =>
    rw [leafTerms, termValue_scale, termValue_append, ha, hb]
    simp only [average]
    ring

theorem leafTerms_coefficients {α : Type} (f : α → ℝ) (a : NJError.Tree α) :
    termCoefficients (leafTerms f a) = weights (erase a) := by
  induction a with
  | leaf i => rfl
  | node a b ha hb =>
    simp only [leafTerms, termCoefficients_scale, termCoefficients_append, ha, hb, erase, weights]

theorem meanTerms_value {α : Type} (d : α → α → ℝ) (a b : NJError.Tree α) :
    termValue (meanTerms d a b) = mean d a b := by
  induction a with
  | leaf i => exact leafTerms_value (d i) b
  | node a c ha hc =>
    rw [meanTerms, termValue_scale, termValue_append, ha, hc]
    simp only [mean, average]
    ring

theorem meanTerms_coefficients {α : Type} (d : α → α → ℝ) (a b : NJError.Tree α) :
    termCoefficients (meanTerms d a b) = cross (weights (erase a)) (weights (erase b)) := by
  induction a with
  | leaf i =>
    simp only [meanTerms, leafTerms_coefficients, erase, weights, cross,
      scale_one, List.append_nil]
  | node a c ha hc =>
    simp only [meanTerms, termCoefficients_scale, termCoefficients_append, ha, hc,
      erase, weights, cross_scale_left, cross_append]

theorem correctionTerms_value {α : Type} (d : α → α → ℝ) (a : NJError.Tree α) :
    termValue (correctionTerms d a) = -correction d a := by
  cases a with
  | leaf i => simp [correctionTerms, termValue, correction]
  | node a b =>
    rw [correctionTerms, termValue_scale, meanTerms_value]
    simp only [correction]
    ring

theorem correctionTerms_coefficients {α : Type} (d : α → α → ℝ) (a : NJError.Tree α) :
    termCoefficients (correctionTerms d a) = negativeCorrection (erase a) := by
  cases a with
  | leaf i => rfl
  | node a b =>
    simp only [correctionTerms, termCoefficients_scale, meanTerms_coefficients,
      erase, negativeCorrection]

theorem reduced_expansion {α : Type} (d : α → α → ℝ) (a b : NJError.Tree α) :
    termValue (reducedTerms d a b) = reduced d a b ∧
    termCoefficients (reducedTerms d a b) = coefficients (erase a) (erase b) := by
  constructor
  · simp only [reducedTerms, termValue_append, meanTerms_value, correctionTerms_value, reduced]
    ring
  · simp only [reducedTerms, termCoefficients_append, meanTerms_coefficients,
      correctionTerms_coefficients, coefficients]

end

end NJError
