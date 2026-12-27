import ClockStretch.Defs

open scoped BigOperators Matrix
open Filter ClockStretch Polynomial Finset

namespace ClockStretchSolution

private noncomputable def gridMatrix {j : ℕ} (first step : ℝ) (s : Fin j → ℝ) :
    Matrix (Fin (j + 2)) (Fin (j + 2)) ℝ := fun row k =>
  Fin.addCases (fun a => Real.exp (-rateAt first step k * s a))
    (fun b : Fin 2 => if b = 0 then 1 else rateAt first step k) row

private theorem grid_mass {j : ℕ} (first step : ℝ) (s : Fin j → ℝ) (w : Fin (j+2) → ℝ) :
    (gridMatrix first step s *ᵥ w) (Fin.natAdd j (0 : Fin 2)) = ∑ k, w k := by
  simp [gridMatrix,Matrix.mulVec,dotProduct]

private theorem grid_mean {j : ℕ} (first step : ℝ) (s : Fin j → ℝ) (w : Fin (j+2) → ℝ) :
    (gridMatrix first step s *ᵥ w) (Fin.natAdd j (1 : Fin 2)) = ∑ k, w k * rateAt first step k := by
  simp [gridMatrix,Matrix.mulVec,dotProduct,mul_comm]

private theorem grid_moment {j : ℕ} (first step : ℝ) (s : Fin j → ℝ) (w : Fin (j+2) → ℝ) (a : Fin j) :
    (gridMatrix first step s *ᵥ w) (Fin.castAdd 2 a) = moment w first step (s a) := by
  simp [gridMatrix,Matrix.mulVec,dotProduct,moment,mul_comm]

private theorem grid_polynomial_zero {j : ℕ} (p : ℝ[X]) (degree : p.natDegree ≤ j + 1)
    (double : p.eval 1 = 0) (deriv : p.derivative.eval 1 = 0)
    (roots : Fin j → ℝ) (distinct : Function.Injective roots) (offOne : ∀ i, roots i ≠ 1)
    (vanish : ∀ i, p.eval (roots i) = 0) : p = 0 := by
  classical
  by_contra pne
  obtain ⟨q, qp⟩ := (dvd_iff_isRoot (a := (1 : ℝ))).mpr double
  have qroot : q.eval 1 = 0 := by
    have equality := congrArg (fun s : ℝ[X] => s.derivative.eval 1) qp
    simpa [derivative_mul, deriv] using equality.symm
  obtain ⟨r, qr⟩ := (dvd_iff_isRoot (a := (1 : ℝ))).mpr qroot
  have factor : p = (X - C 1) ^ 2 * r := by rw [qp,qr,pow_two,mul_assoc]
  have rne : r ≠ 0 := fun h => pne (by simp [factor,h])
  have en : (X - C (1 : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero _)
  have deg : 2 + r.natDegree ≤ j + 1 := by
    rw [factor, natDegree_mul en rne, natDegree_pow, natDegree_X_sub_C] at degree
    simpa using degree
  have rroot (i : Fin j) : r.IsRoot (roots i) := by
    have split := vanish i
    rw [factor, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at split
    exact (mul_eq_zero.mp split).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (offOne i)))
  have sub : univ.image roots ⊆ r.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots rne).mpr (rroot i))
  have count : j ≤ r.natDegree := calc
    j = (univ.image roots).card := by rw [card_image_of_injective _ distinct]; simp
    _ ≤ r.roots.toFinset.card := card_le_card sub
    _ ≤ r.roots.card := Multiset.toFinset_card_le _
    _ ≤ r.natDegree := card_roots' r
  omega

private theorem grid_det_ne_zero {j : ℕ} (first step : ℝ) (step_pos : 0 < step)
    (s : Fin j → ℝ) (positive : ∀ i, 0 < s i) (distinct : Function.Injective s) :
    (gridMatrix first step s).det ≠ 0 := by
  classical
  intro det
  obtain ⟨v, ne, zero⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := gridMatrix first step s)).mpr det
  have mass : ∑ k, v k = 0 := by rw [← grid_mass first step s, zero]; rfl
  have mean : ∑ k, v k * rateAt first step k = 0 := by rw [← grid_mean first step s, zero]; rfl
  have linear : ∑ k, v k * (k.val : ℝ) = 0 := by
    unfold rateAt at mean
    simp_rw [mul_add, ← mul_left_comm step, sum_add_distrib, ← sum_mul, ← mul_sum, mass, zero_mul, zero_add] at mean
    exact (mul_eq_zero.mp mean).resolve_left step_pos.ne'
  let p : ℝ[X] := ∑ k : Fin (j + 2), monomial k.val (v k)
  have deg : p.natDegree ≤ j + 1 := by
    apply natDegree_sum_le_of_forall_le
    exact fun k _ => (natDegree_monomial_le _).trans (by omega)
  have p1 : p.eval 1 = 0 := by simpa [p,eval_finsetSum,eval_monomial] using mass
  have d1 : p.derivative.eval 1 = 0 := by
    simpa [p,derivative_sum,eval_finsetSum,derivative_monomial,eval_monomial] using linear
  let base := fun i => Real.exp (-(step * s i))
  have inj : Function.Injective base := by
    intro a b eq
    apply distinct
    have eq' := Real.exp_injective eq
    change -(step * s a) = -(step * s b) at eq'
    exact mul_left_cancel₀ step_pos.ne' (neg_injective eq')
  have off (i : Fin j) : base i ≠ 1 :=
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos step_pos (positive i)))).ne
  have eval0 (i : Fin j) : p.eval (base i) = 0 := by
    have obs : moment v first step (s i) = 0 := by rw [← grid_moment first step s, zero]; rfl
    have model (k : Fin (j+2)) : Real.exp (-rateAt first step k * s i) =
        Real.exp (-first * s i) * base i ^ k.val := by
      rw [show -rateAt first step k * s i = -first * s i + (k.val : ℝ) * (-(step * s i)) by unfold rateAt; ring,
        Real.exp_add, Real.exp_nat_mul]
    unfold moment at obs
    simp_rw [model, mul_left_comm _ (Real.exp _), ← mul_sum] at obs
    have eq := (mul_eq_zero.mp obs).resolve_left (Real.exp_ne_zero _)
    simpa [p,eval_finsetSum,eval_monomial,mul_comm] using eq
  have pzero := grid_polynomial_zero p deg p1 d1 base inj off eval0
  apply ne
  funext k
  have atK : p.coeff k.val = 0 := by rw [pzero, coeff_zero]
  have coeffK : p.coeff k.val = v k := by
    unfold p
    rw [finsetSum_coeff, sum_eq_single k]
    · simp
    · intro x _ diff
      have nk : k.val ≠ x.val := fun eq => diff (Fin.ext eq.symm)
      simp [coeff_monomial,nk]
    · simp
  exact coeffK.symm.trans atK

/-- Positive weights on an arithmetic rate grid persist under small perturbations of distinct exponents. -/
theorem preserve_grid_moments_locally {j : ℕ} (first step : ℝ)
    (step_pos : 0 < step) (exponents : Fin j → ℝ → ℝ)
    (exponents_pos : ∀ i, 0 < exponents i 0)
    (different : Function.Injective fun i => exponents i 0)
    (cont : ∀ i, ContinuousAt (exponents i) 0)
    (w : Fin (j + 2) → ℝ) (pos : ∀ i, 0 < w i)
    (unit : ∑ i, w i = 1)
    (mean : ∑ i, w i * rateAt first step i = 1) :
    ∀ᶠ t in nhds (0 : ℝ), ∃ w' : Fin (j + 2) → ℝ,
      (∀ i, 0 < w' i) ∧ (∑ i, w' i = 1) ∧
      (∑ i, w' i * rateAt first step i = 1) ∧
      (∀ a, moment w' first step (exponents a t) =
        moment w first step (exponents a 0)) := by
  classical
  let A := fun t : ℝ => gridMatrix first step (fun i => exponents i t)
  let target := A 0 *ᵥ w
  let weights := fun t => (A t)⁻¹ *ᵥ target
  have det0 : (A 0).det ≠ 0 := grid_det_ne_zero first step step_pos _ exponents_pos different
  have hA : ContinuousAt A 0 := by
    apply continuousAt_pi.mpr
    intro row
    apply continuousAt_pi.mpr
    intro k
    refine Fin.addCases ?_ ?_ row
    · intro a
      simp only [A,gridMatrix,Fin.addCases_left]
      exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (cont a))
    · intro b
      simp only [A,gridMatrix,Fin.addCases_right]
      exact continuousAt_const
  have detCont : ContinuousAt (fun t => (A t).det) 0 := continuous_id.matrix_det.continuousAt.comp hA
  have invertibleNear := detCont.eventually_ne det0
  have hInv : ContinuousAt (fun t => (A t)⁻¹) 0 := by
    apply (continuousAt_matrix_inv (A 0) ?_).comp hA
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ det0
  have wCont : ContinuousAt weights 0 := by
    apply continuousAt_pi.mpr
    intro i
    unfold weights Matrix.mulVec dotProduct
    have term (k : Fin (j + 2)) : ContinuousAt (fun t => (A t)⁻¹ i k * target k) 0 :=
      ((continuousAt_pi.mp (continuousAt_pi.mp hInv i) k)).mul continuousAt_const
    have all (s : Finset (Fin (j + 2))) : ContinuousAt (fun t => ∑ k ∈ s, (A t)⁻¹ i k * target k) 0 := by
      induction s using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0)
      | @insert k s hk ih => simp only [sum_insert hk]; exact (term k).add ih
    exact all univ
  have atzero : weights 0 = w := by
    unfold weights target
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det0), Matrix.one_mulVec]
  have positiveNear : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < weights t i := by
    apply Filter.eventually_all.mpr
    intro i
    have pos0 : 0 < weights 0 i := by rw [atzero]; exact pos i
    exact ((continuousAt_pi.mp wCont i).eventually (lt_mem_nhds pos0))
  filter_upwards [invertibleNear,positiveNear] with t ht hpos
  have eq : A t *ᵥ weights t = target := by
    unfold weights
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht), Matrix.one_mulVec]
  refine ⟨weights t, hpos, ?_, ?_, fun a => ?_⟩
  · have row := congrFun eq (Fin.natAdd j (0 : Fin 2))
    simpa [A,target,grid_mass,unit] using row
  · have row := congrFun eq (Fin.natAdd j (1 : Fin 2))
    simpa [A,target,grid_mean,mean] using row
  · have row := congrFun eq (Fin.castAdd 2 a)
    simpa [A,target,grid_moment] using row

end ClockStretchSolution
