module
public import FastFlank.Defs

/-! Probability normalization, word generating functions, and tree
marginalization for the finite-time TKF91 model. -/
public noncomputable section
namespace FastFlank
open NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
private theorem entry_exponential_hasSum {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (a b : A) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (M^n) a b) ((exp M) a b) := by
  let value : Matrix A A ℝ →+ ℝ :=
    { toFun := fun x => x a b, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have value_continuous : Continuous value := by
    change Continuous (fun x : Matrix A A ℝ => x a b)
    exact (continuous_apply b).comp (continuous_apply a)
  have series := (expSeries_summable' (𝕂 := ℝ) M).hasSum.map value value_continuous
  rw [exp_eq_tsum ℝ]
  simpa only [Matrix.smul_apply, smul_eq_mul, show ∀ x, value x = x a b from fun _ => rfl,
    Function.comp_def] using series

theorem subst_exponential {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (a b : A) :
    subst p s a b = (exp (𝔸 := Matrix A A ℝ) (s • p.generator)) a b := rfl

theorem subst_series {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (a b : A) :
    let Q : Matrix A A ℝ := p.generator
    subst p s a b = ∑' n : ℕ,
      (s ^ n / (n.factorial : ℝ)) * ((Q ^ n) a b) := by
  let Q : Matrix A A ℝ := p.generator
  let M : Matrix A A ℝ := s • Q
  change (exp M) a b = _
  rw [← (entry_exponential_hasSum M a b).tsum_eq]
  apply tsum_congr
  intro n
  change (n.factorial : ℝ)⁻¹ * (((s • Q : Matrix A A ℝ)^n) a b) =
    (s^n / (n.factorial : ℝ)) * (Q^n) a b
  rw [smul_pow, Matrix.smul_apply]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

private theorem nonnegative_exponential {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (nonnegative : ∀ a b, 0 ≤ M a b) (a b : A) :
    0 ≤ (exp M) a b := by
  have powers (n : ℕ) : ∀ a b, 0 ≤ (M^n) a b := by
    induction n with
    | zero =>
      intro a b
      simp [Matrix.one_apply]
      split <;> positivity
    | succ n ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (ih a j) (nonnegative j b))
  rw [← (entry_exponential_hasSum M a b).tsum_eq]
  exact tsum_nonneg (fun n => mul_nonneg (by positivity) (powers n a b))

theorem subst_nonnegative {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a b : A) :
    0 ≤ subst p s a b := by
  let shift : ℝ := ∑ x : A, |p.generator x x|
  let M : Matrix A A ℝ := s • p.generator
  let K : Matrix A A ℝ := M + algebraMap ℝ _ (s * shift)
  have positiveK (i j : A) : 0 ≤ K i j := by
    have hShift : |p.generator i i| ≤ shift :=
      Finset.single_le_sum (fun x _ => abs_nonneg (p.generator x x)) (Finset.mem_univ i)
    change 0 ≤ s * p.generator i j +
      (algebraMap ℝ (Matrix A A ℝ) (s * shift)) i j
    rw [Matrix.algebraMap_eq_diagonal]
    change 0 ≤ s * p.generator i j + (Matrix.diagonal (fun _ : A => s * shift)) i j
    by_cases ij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      have positive : 0 ≤ p.generator i i + shift := by
        linarith [neg_abs_le (p.generator i i)]
      simpa [mul_add] using mul_nonneg hs positive
    · rw [Matrix.diagonal_apply_ne _ ij, add_zero]
      exact mul_nonneg hs (hp.2.2.2.2.1 i j ij)
  have decompose : M = K + algebraMap ℝ _ (-(s * shift)) := by
    dsimp [K]
    rw [map_neg]
    abel
  have expScalar : exp (algebraMap ℝ (Matrix A A ℝ) (-(s * shift))) =
      algebraMap ℝ (Matrix A A ℝ) (Real.exp (-(s * shift))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix A A ℝ) _).symm
  rw [subst_exponential]
  change 0 ≤ (exp M) a b
  rw [decompose, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _), expScalar,
    Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, Matrix.smul_apply]
  exact mul_nonneg (Real.exp_nonneg _) (nonnegative_exponential K positiveK a b)

private theorem scaled_row_sum {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (a : A) :
    ∑ b, (s • (p.generator : Matrix A A ℝ)) a b = 0 := by
  change ∑ b, s * p.generator a b = 0
  rw [← Finset.mul_sum, hp.2.2.2.2.2.1 a, mul_zero]

private theorem scaled_equilibrium_sum {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (b : A) :
    ∑ a, p.pi a * (s • (p.generator : Matrix A A ℝ)) a b = 0 := by
  calc
    _ = ∑ a, p.pi b * (s • (p.generator : Matrix A A ℝ)) b a := by
      apply Finset.sum_congr rfl
      intro a _
      change p.pi a * (s * p.generator a b) = p.pi b * (s * p.generator b a)
      have balance := hp.2.2.2.2.2.2 a b
      calc
        _ = s * (p.pi a * p.generator a b) := by ring
        _ = s * (p.pi b * p.generator b a) := by rw [balance]
        _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum, scaled_row_sum p hp s b, mul_zero]

theorem subst_row_total {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (a : A) :
    ∑ b, subst p s a b = 1 := by
  let M : Matrix A A ℝ := s • p.generator
  have rows : ∀ i : A, ∑ j, M i j = 0 := scaled_row_sum p hp s
  have rowPow (n : ℕ) : ∑ b, (M ^ n) a b = if n = 0 then 1 else 0 := by
    cases n with
    | zero => simp [Matrix.one_apply]
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, rows]
  simp only [subst_exponential]
  change ∑ b, (exp M) a b = 1
  have eq (b : A) := (entry_exponential_hasSum M a b).tsum_eq
  simp_rw [← eq]
  rw [← Summable.tsum_finsetSum (fun b _ => (entry_exponential_hasSum M a b).summable)]
  simp only [← Finset.mul_sum, rowPow]
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn
    simp [hn]

theorem subst_stationary {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (b : A) :
    ∑ a, p.pi a * subst p s a b = p.pi b := by
  let M : Matrix A A ℝ := s • p.generator
  have stable : ∀ j : A, ∑ i, p.pi i * M i j = 0 := scaled_equilibrium_sum p hp s
  have powStable (n : ℕ) : ∑ a, p.pi a * (M ^ n) a b = if n = 0 then p.pi b else 0 := by
    cases n with
    | zero => simp [Matrix.one_apply, mul_ite]
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, pow_succ', Matrix.mul_apply, Finset.mul_sum]
      simp_rw [← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, stable]
  simp only [subst_exponential]
  change ∑ a, p.pi a * (exp M) a b = p.pi b
  have eq (a : A) := (entry_exponential_hasSum M a b).tsum_eq
  simp_rw [← eq, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun a _ => (entry_exponential_hasSum M a b).summable.mul_left (p.pi a))]
  simp_rw [mul_left_comm (p.pi _) ((_:ℝ)⁻¹), ← Finset.mul_sum, powStable]
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn
    simp [hn]

private theorem rho_range {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    0 < rho p ∧ rho p < 1 :=
  ⟨div_pos hp.1 (hp.1.trans hp.2.1), (div_lt_one (hp.1.trans hp.2.1)).mpr hp.2.1⟩

private theorem decay_range {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) : 0 < decay p s ∧ decay p s ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hp.2.1.le)) hs)⟩

private theorem mortality_denominator_pos {A : Type} [Fintype A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) : 0 < 1 - rho p * decay p s := by
  have v := rho_range p hp
  have z := decay_range p hp s hs
  have pz : rho p * decay p s ≤ rho p := by
    simpa using mul_le_mul_of_nonneg_left z.2 v.1.le
  linarith [v.2]

private theorem emptyBlock_range {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) : 0 ≤ emptyBlock p s ∧ emptyBlock p s ≤ 1 := by
  have z := decay_range p hp s hs
  have r := rho_range p hp
  have den := mortality_denominator_pos p hp s hs
  have prod : rho p * decay p s ≤ decay p s := by
    simpa using mul_le_mul_of_nonneg_right r.2.le z.1.le
  refine ⟨div_nonneg (sub_nonneg.mpr z.2) den.le, (div_le_one den).mpr ?_⟩
  linarith

private theorem beta_range {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) : 0 ≤ rho p * emptyBlock p s ∧ rho p * emptyBlock p s < 1 := by
  have r := rho_range p hp
  have d := emptyBlock_range p hp s hs
  refine ⟨mul_nonneg r.1.le d.1, ?_⟩
  have bound : rho p * emptyBlock p s ≤ rho p := by
    simpa using mul_le_mul_of_nonneg_left d.2 r.1.le
  exact bound.trans_lt r.2

/-- The replacement-descendant coefficient in a mortal block is nonnegative. -/
theorem mortality_replacement_nonneg {A : Type} [Fintype A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ 1 - Real.exp (-p.death * s) - emptyBlock p s := by
  let r := rho p
  let z := decay p s
  let survive := Real.exp (-p.death * s)
  have rVal : r * p.death = p.birth := by
    dsimp [r, rho]
    field_simp [(hp.1.trans hp.2.1).ne']
  obtain ⟨rPos, rLt⟩ : 0 < r ∧ r < 1 := rho_range p hp
  have den : 0 < 1 - r * z := mortality_denominator_pos p hp s hs
  have alpha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p.birth * s)) (sub_nonneg.mpr rLt.le)
  have beta := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(p.death - p.birth) * s)) rPos.le
  have zero : (1 - r) * (p.birth * s + 1) + r * (-(p.death - p.birth) * s + 1) = 1 := by
    calc
      _ = 1 + (p.birth - r * p.death) * s := by ring
      _ = _ := by rw [rVal]; ring
  have combination : 1 ≤ (1-r) * Real.exp (p.birth*s) + r*z := by
    calc
      1 = _ := zero.symm
      _ ≤ _ := add_le_add alpha beta
  have survPos : 0 < survive := Real.exp_pos _
  have connection : Real.exp (p.birth * s) * survive = z := by
    dsimp [survive, z, decay]
    rw [← Real.exp_add]
    congr 1
    ring
  have evolve := mul_le_mul_of_nonneg_right combination survPos.le
  rw [add_mul, mul_assoc (1-r), connection] at evolve
  have main : survive ≤ (1 - r) * z / (1 - r*z) := by
    apply (le_div_iff₀ den).mpr
    linarith [evolve]
  have remaining : 1 - emptyBlock p s = (1-r)*z/(1-r*z) := by
    change 1 - (1-z)/(1-r*z) = _
    apply (eq_div_iff den.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ den.ne']
    ring
  change 0 ≤ 1 - survive - emptyBlock p s
  rw [← remaining] at main
  linarith

private theorem letterMass_nonneg {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) (w : Word A) :
    0 ≤ letterMass p w := by
  unfold letterMass
  exact List.prod_nonneg (by
    intro z mem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
    exact hp.2.2.1 a)

private theorem stationary_nonneg {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (w : Word A) : 0 ≤ stationary p w := by
  obtain ⟨h0,h1⟩ := rho_range p hp
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0.le _)) (letterMass_nonneg p hp w)

/-- Summation over words with independent stationary letters reduces to
summation of the length weight. -/
theorem iidLength_hasSum {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (g : ℕ → ℝ) (gnonneg : ∀ n, 0 ≤ g n) (z : ℝ) (hg : HasSum g z) :
    HasSum (fun w : Word A => g w.length * letterMass p w) z := by
  classical
  let F (u : Σ n, Fin n → A) : ℝ := g u.1 * ∏ i, p.pi (u.2 i)
  have normalized (n : ℕ) : ∑ f : Fin n → A, ∏ i, p.pi (f i) = 1 := by
    rw [← Fintype.sum_pow, hp.2.2.2.1, one_pow]
  have inner (n : ℕ) : (∑' u : Fin n → A, F ⟨n, u⟩) = g n := by
    rw [tsum_fintype]
    dsimp [F]
    rw [← Finset.mul_sum, normalized, mul_one]
  have finite (n : ℕ) : Summable (fun u : Fin n → A => F ⟨n, u⟩) := (hasSum_fintype _).summable
  have summable : Summable F := (summable_sigma_of_nonneg
      (fun u => mul_nonneg (gnonneg u.1) (Finset.prod_nonneg (fun i _ => hp.2.2.1 _)))).mpr
    ⟨finite, hg.summable.congr (fun n => (inner n).symm)⟩
  have total : HasSum F z := by
    have h := summable.hasSum
    rw [Summable.tsum_sigma' finite summable] at h
    simp_rw [inner] at h
    rwa [hg.tsum_eq] at h
  have h := List.equivSigmaTuple.hasSum_iff.mpr total
  have identity (w : Word A) : F (List.equivSigmaTuple w) = g w.length * letterMass p w := by
    unfold F letterMass
    change g w.length * (∏ i : Fin w.length, p.pi (w.get i)) = g w.length * (w.map p.pi).prod
    have expanded := congrArg (fun words : Word A => (words.map p.pi).prod) (List.ofFn_get w)
    have value : (∏ i : Fin w.length, p.pi (w.get i)) = (List.map p.pi w).prod := by
      simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_def] using expanded
    rw [value]
  change HasSum (fun w : Word A => F (List.equivSigmaTuple w)) z at h
  have funcs : (fun w : Word A => F (List.equivSigmaTuple w)) =
      (fun w : Word A => g w.length * letterMass p w) := funext identity
  rwa [funcs] at h

theorem stationary_word_pgf {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun w : Word A => stationary p w * u^w.length)
      ((1-rho p)/(1-rho p * u)) := by
  obtain ⟨rPos, rLt⟩ := rho_range p hp
  have termNonneg : 0 ≤ rho p * u := mul_nonneg rPos.le hu.1
  have termLt : rho p * u < 1 := (by
    simpa using mul_le_mul_of_nonneg_left hu.2 rPos.le : rho p*u ≤ rho p).trans_lt rLt
  have series := (hasSum_geometric_of_lt_one termNonneg termLt).mul_left (1-rho p)
  have expanded := iidLength_hasSum p hp _ (fun n => mul_nonneg (by linarith) (pow_nonneg termNonneg n)) _ series
  have pointwise (w : Word A) :
      (1-rho p)*(rho p*u)^w.length * letterMass p w =
        stationary p w * u^w.length := by
    unfold stationary
    rw [mul_pow]
    ring
  have conversion : (fun w : Word A => (1-rho p)*(rho p*u)^w.length * letterMass p w) =
      (fun w : Word A => stationary p w * u^w.length) := funext pointwise
  rw [conversion] at expanded
  simpa [div_eq_mul_inv] using expanded

theorem stationary_word_hasSum {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    HasSum (stationary p) 1 := by
  have row := stationary_word_pgf p hp 1 (by norm_num)
  have rne : 1-rho p ≠ 0 := (sub_pos.mpr (rho_range p hp).2).ne'
  simpa [rne] using row

theorem immortal_word_pgf {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let beta := rho p * emptyBlock p s
    HasSum (fun w : Word A => immortalBlock p s w * u^w.length)
      ((1-beta)/(1-beta*u)) := by
  let beta := rho p * emptyBlock p s
  obtain ⟨nonneg, below⟩ : 0 ≤ beta ∧ beta < 1 := beta_range p hp s hs
  have xSign : 0 ≤ beta * u := mul_nonneg nonneg hu.1
  have xLt : beta * u < 1 :=
    (by simpa using mul_le_mul_of_nonneg_left hu.2 nonneg : beta*u ≤ beta).trans_lt below
  have series := (hasSum_geometric_of_lt_one xSign xLt).mul_left (1-beta)
  have expanded := iidLength_hasSum p hp _ (fun n => mul_nonneg (by linarith) (pow_nonneg xSign n)) _ series
  have pointwise (w : Word A) :
      (1-beta)*(beta*u)^w.length * letterMass p w = immortalBlock p s w * u^w.length := by
    change (1-beta)*(beta*u)^w.length * letterMass p w =
      (1-beta)*beta^w.length*letterMass p w*u^w.length
    rw [mul_pow]
    ring
  rw [show (fun w : Word A => (1-beta)*(beta*u)^w.length * letterMass p w) =
    (fun w : Word A => immortalBlock p s w * u^w.length) from funext pointwise] at expanded
  simpa [div_eq_mul_inv] using expanded

private theorem immortalBlock_nonneg {A : Type} [Fintype A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (w : Word A) : 0 ≤ immortalBlock p s w :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr (beta_range p hp s hs).2.le)
    (pow_nonneg (beta_range p hp s hs).1 _)) (letterMass_nonneg p hp _)

private theorem mortalBlock_nonneg {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A) (w : Word A) : 0 ≤ mortalBlock p s a w := by
  cases w with
  | nil => exact (emptyBlock_range p hp s hs).1
  | cons b tail =>
    let d := emptyBlock p s
    let beta := rho p * d
    have replacement := mortality_replacement_nonneg p hp s hs
    have survival := Real.exp_nonneg (-p.death * s)
    have bound := beta_range p hp s hs
    have weight := add_nonneg (mul_nonneg survival (subst_nonnegative p hp s hs a b))
      (mul_nonneg replacement (hp.2.2.1 b))
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr bound.2.le) (pow_nonneg bound.1 _))
      weight) (letterMass_nonneg p hp tail)

private theorem nonneg_product_hasSum {X Y : Type} (f : X → ℝ) (g : Y → ℝ)
    (fn : ∀ x, 0 ≤ f x) (gn : ∀ y, 0 ≤ g y) (a b : ℝ)
    (fs : HasSum f a) (gs : HasSum g b) :
    HasSum (fun xy : X × Y => f xy.1 * g xy.2) (a*b) := by
  apply fs.mul gs
  refine (summable_prod_of_nonneg (fun xy => mul_nonneg (fn xy.1) (gn xy.2))).2 ⟨?_, ?_⟩
  · intro x
    exact (gs.mul_left (f x)).summable
  · have summed (x : X) : (∑' y, f x * g y) = f x * b := (gs.mul_left (f x)).tsum_eq
    exact (fs.mul_right b).summable.congr (fun x => (summed x).symm)

private def wordHeadEquiv (A : Type) : Unit ⊕ (A × Word A) ≃ Word A where
  toFun x := match x with
    | .inl _ => []
    | .inr (b,tail) => b :: tail
  invFun w := match w with
    | [] => .inl ()
    | b :: tail => .inr (b,tail)
  left_inv := by rintro (_ | ⟨_, _⟩) <;> simp
  right_inv := by rintro (_ | _) <;> rfl

private theorem mortal_head_total {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (a : A) :
    ∑ b, (Real.exp (-p.death * s) * subst p s a b +
      (1 - Real.exp (-p.death * s) - emptyBlock p s) * p.pi b) = 1 - emptyBlock p s := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, subst_row_total p hp,
    hp.2.2.2.1]
  ring

theorem mortal_word_pgf {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A) (hp : p.Valid)
    (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    let d := emptyBlock p s
    let beta := rho p * d
    HasSum (fun w : Word A => mortalBlock p s a w * u^w.length)
      (d + (1-d)*u*((1-beta)/(1-beta*u))) := by
  let d := emptyBlock p s
  let beta := rho p * d
  let h := (1-beta)/(1-beta*u)
  let f (b : A) := Real.exp (-p.death * s) * subst p s a b + (1-Real.exp (-p.death*s)-d)*p.pi b
  have sign (b : A) : 0 ≤ f b := add_nonneg
    (mul_nonneg (Real.exp_nonneg _) (subst_nonnegative p hp s hs a b))
    (mul_nonneg (mortality_replacement_nonneg p hp s hs) (hp.2.2.1 b))
  have fsum : HasSum f (1-d) := (mortal_head_total p hp s a) ▸ hasSum_fintype f
  let g (w : Word A) := immortalBlock p s w * u^w.length
  have gsum : HasSum g h := immortal_word_pgf p hp s u hs hu
  have gsign (w : Word A) : 0 ≤ g w :=
    mul_nonneg (immortalBlock_nonneg p hp s hs w) (pow_nonneg hu.1 _)
  let ff (z : Unit ⊕ (A × Word A)) : ℝ := mortalBlock p s a (wordHeadEquiv A z) *
    u^(wordHeadEquiv A z).length
  have left : HasSum (ff ∘ Sum.inl) d := by
    have finite := hasSum_fintype (fun _ : Unit => d)
    simpa [ff, wordHeadEquiv, Function.comp_def, mortalBlock, d] using finite
  have right : HasSum (ff ∘ Sum.inr) ((1-d)*u*h) := by
    have inner := (nonneg_product_hasSum f g sign gsign _ _ fsum gsum).mul_right u
    have terms (z : A × Word A) : (ff ∘ Sum.inr) z = (f z.1 * g z.2) * u := by
      obtain ⟨b, tail⟩ := z
      simp only [ff, wordHeadEquiv, Equiv.coe_fn_mk, Function.comp_apply, mortalBlock,
        List.length_cons, pow_succ, f, g, immortalBlock, d]
      ring
    rw [show (ff ∘ Sum.inr) = _ from funext terms]
    simpa only [mul_assoc, mul_comm h u] using inner
  have final := left.sum right
  exact (wordHeadEquiv A).hasSum_iff.mp final

private def wordSplitsEquiv (A : Type) : (Σ w : Word A, Fin (w.length+1)) ≃ Word A × Word A where
  toFun x := (x.1.take x.2.val, x.1.drop x.2.val)
  invFun x := ⟨x.1 ++ x.2, ⟨x.1.length, by simp⟩⟩
  left_inv := by
    rintro ⟨w, i⟩
    have len : i.val ≤ w.length := by have := i.isLt; omega
    have joined := List.take_append_drop i.val w
    apply Sigma.ext joined
    apply (Fin.heq_ext_iff (congrArg (fun v : Word A => v.length + 1) joined)).2
    simp [List.length_take, min_eq_left len]
  right_inv := by
    rintro ⟨left,right⟩
    simp

/-- Summing the word-concatenation convolution factors a generating function
into the generating functions of the two consecutive parts. -/
theorem convolution_pgf {A : Type} (f g : Word A → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (fn : ∀ w, 0 ≤ f w) (gn : ∀ w, 0 ≤ g w) (a b : ℝ)
    (fs : HasSum (fun w => f w * u^w.length) a)
    (gs : HasSum (fun w => g w * u^w.length) b) :
    HasSum (fun w : Word A => (∑ j ∈ Finset.range (w.length+1), f (w.take j) * g (w.drop j)) * u^w.length) (a*b) := by
  let E := wordSplitsEquiv A
  let P (xy : Word A × Word A) := (f xy.1*u^xy.1.length) * (g xy.2*u^xy.2.length)
  have both : HasSum P (a*b) := nonneg_product_hasSum _ _
    (fun w => mul_nonneg (fn w) (pow_nonneg hu _)) (fun w => mul_nonneg (gn w) (pow_nonneg hu _))
    a b fs gs
  have mapped : HasSum (P ∘ E) (a*b) := E.hasSum_iff.mpr both
  apply HasSum.sigma mapped
  intro w
  have mm (j : Fin (w.length+1)) :
      P (E ⟨w,j⟩) = (f (w.take j.val) * g (w.drop j.val)) * u^w.length := by
    have len : (w.take j.val).length + (w.drop j.val).length = w.length := by
      rw [← List.length_append, List.take_append_drop]
    change (f (w.take j.val)*u^(w.take j.val).length) *
      (g (w.drop j.val)*u^(w.drop j.val).length) = _
    have exponent := congrArg (fun n : ℕ => u^n) len
    simp only [pow_add] at exponent
    rw [← exponent]
    ring
  have sumEq : (∑ j : Fin (w.length+1), P (E ⟨w,j⟩)) =
      (∑ j ∈ Finset.range (w.length+1), f (w.take j) * g (w.drop j)) * u^w.length := by
    simp only [mm, ← Finset.sum_mul]
    exact congrArg (· * u^w.length)
      (Fin.sum_univ_eq_sum_range (fun j => f (w.take j) * g (w.drop j)) (w.length+1))
  rw [← sumEq]
  exact hasSum_fintype (fun j : Fin (w.length+1) => P (E ⟨w,j⟩))

private theorem mortalConvolution_nonneg {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x y : Word A) : 0 ≤ mortalConvolution p s x y := by
  induction x generalizing y with
  | nil =>
    simp only [mortalConvolution]
    split <;> norm_num
  | cons a xs ih =>
    rw [mortalConvolution]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (mortalBlock_nonneg p hp s hs a _) (ih _))

theorem edge_nonneg {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x y : Word A) : 0 ≤ edge p s x y := by
  unfold edge
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (immortalBlock_nonneg p hp s hs _)
    (mortalConvolution_nonneg p hp s hs _ _))

def immortalPGF {A : Type} (p : Parameters A) (s u : ℝ) : ℝ :=
  let beta := rho p * emptyBlock p s
  (1-beta)/(1-beta*u)

def mortalPGF {A : Type} (p : Parameters A) (s u : ℝ) : ℝ :=
  let d := emptyBlock p s
  d + (1-d)*u*immortalPGF p s u

private theorem nil_word_hasSum {A : Type} [DecidableEq A] (u : ℝ) :
    HasSum (fun y : Word A => (if y = [] then (1:ℝ) else 0)*u^y.length) 1 := by
  let term (w : Word A) : ℝ := (if w = [] then (1:ℝ) else 0)*u^w.length
  have finite : ∀ w ∉ ({[]} : Finset (Word A)), term w = 0 := by
    intro w hw
    simp [term, Finset.notMem_singleton.mp hw]
  have h : HasSum term (∑ w ∈ ({[]} : Finset (Word A)), term w) :=
    hasSum_sum_of_ne_finset_zero finite
  simpa [term] using h

private theorem mortalConvolution_pgf {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Word A) :
    HasSum (fun y => mortalConvolution p s x y * u^y.length) ((mortalPGF p s u)^x.length) := by
  induction x with
  | nil => simpa [mortalConvolution] using nil_word_hasSum (A := A) u
  | cons a xs ih =>
    have step := convolution_pgf (mortalBlock p s a) (mortalConvolution p s xs) u hu.1
      (mortalBlock_nonneg p hp s hs a) (mortalConvolution_nonneg p hp s hs xs)
      (mortalPGF p s u) _ (mortal_word_pgf p hp s u hs hu a) ih
    simpa only [List.length_cons, mortalConvolution, pow_succ'] using step

theorem edge_length_pgf {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Word A) :
    HasSum (fun y => edge p s x y * u^y.length)
      (immortalPGF p s u * (mortalPGF p s u)^x.length) :=
  convolution_pgf (immortalBlock p s) (mortalConvolution p s x) u hu.1
    (immortalBlock_nonneg p hp s hs) (mortalConvolution_nonneg p hp s hs x)
    _ _ (immortal_word_pgf p hp s u hs hu) (mortalConvolution_pgf p hp s u hs hu x)

theorem edge_hasSum {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x : Word A) :
    HasSum (edge p s x) 1 := by
  have ee := edge_length_pgf p hp s 1 hs (by norm_num) x
  have denom : 1 - rho p * emptyBlock p s ≠ 0 := (sub_pos.mpr (beta_range p hp s hs).2).ne'
  have h : immortalPGF p s 1 = 1 := by simp [immortalPGF, denom]
  have g : mortalPGF p s 1 = 1 := by simp [mortalPGF, h]
  simpa [h,g] using ee

def TreeObservations (A : Type) {k : ℕ} : Tree k → Type
  | .leaf _ => Word A
  | .branch _ l _ r => TreeObservations A l × TreeObservations A r

private def observationsFromWords {A : Type} {k : ℕ} (w : LeafWords A k) :
    (t : Tree k) → TreeObservations A t
  | .leaf i => w i
  | .branch _ l _ r => (observationsFromWords w l, observationsFromWords w r)

private def observationAt {A : Type} {k : ℕ} (i : Fin k) :
    (t : Tree k) → TreeObservations A t → Option (Word A)
  | .leaf j, w => if i = j then some w else none
  | .branch _ l _ r, o =>
    match observationAt i l o.1 with
    | some found => some found
    | none => observationAt i r o.2

private theorem observationAt_present {A : Type} {k : ℕ} (t : Tree k)
    (o : TreeObservations A t) (i : Fin k) :
    (observationAt i t o).isSome ↔ i ∈ t.labels := by
  induction t with
  | leaf j => by_cases eq : i = j <;> simp [observationAt, Tree.labels, eq] <;> rfl
  | branch sl l sr r ihl ihr =>
    change (match observationAt i l o.1 with
      | some found => some found
      | none => observationAt i r o.2).isSome ↔ i ∈ l.labels ++ r.labels
    have eqL := ihl o.1
    have eqR := ihr o.2
    cases h : observationAt i l o.1 with
    | none => simp [h] at eqL; simp [eqL, eqR]
    | some found => simp [h] at eqL; simp [eqL]

private theorem observationAt_read {A : Type} {k : ℕ} (t : Tree k)
    (w : LeafWords A k) (i : Fin k) :
    observationAt i t (observationsFromWords w t) = if i ∈ t.labels then some (w i) else none := by
  induction t with
  | leaf j =>
    by_cases eq : i = j
    · subst j
      simp [observationAt, observationsFromWords, Tree.labels]
    · simp [observationAt, observationsFromWords, Tree.labels, eq]
  | branch sl l sr r ihl ihr =>
    simp only [observationAt, observationsFromWords, Tree.labels, List.mem_append, ihl, ihr]
    split <;> simp_all

private theorem observationsFromWords_determined {A : Type} {k : ℕ} (t : Tree k)
    (unique : t.labels.Nodup) (o : TreeObservations A t) (w : LeafWords A k)
    (same : ∀ i ∈ t.labels, observationAt i t o = some (w i)) :
    observationsFromWords w t = o := by
  induction t with
  | leaf i =>
    have atI := same i (by simp [Tree.labels])
    simp [observationAt] at atI
    exact Option.some.inj atI.symm
  | branch sl l sr r ihl ihr =>
    change (l.labels ++ r.labels).Nodup at unique
    obtain ⟨lUnique, rUnique, distinct⟩ := List.nodup_append.mp unique
    have groupL (i : Fin k) (present : i ∈ l.labels) : observationAt i l o.1 = some (w i) := by
      have atI := same i (List.mem_append_left _ present)
      change (match observationAt i l o.1 with
        | some found => some found
        | none => observationAt i r o.2) = some (w i) at atI
      have seen := (observationAt_present l o.1 i).2 present
      cases h : observationAt i l o.1 with
      | none => simp [h] at seen
      | some val => simpa [h] using atI
    have groupR (i : Fin k) (present : i ∈ r.labels) : observationAt i r o.2 = some (w i) := by
      have atI := same i (List.mem_append_right _ present)
      have notLeft : i ∉ l.labels := fun h => distinct i h i present rfl
      have absent : observationAt i l o.1 = none := by
        have noSome := mt (observationAt_present l o.1 i).1 notLeft
        simpa using noSome
      simpa [observationAt, absent] using atI
    exact Prod.ext (ihl lUnique o.1 groupL) (ihr rUnique o.2 groupR)

private def treeObservationEquiv {A : Type} {k : ℕ} (t : Tree k)
    (unique : t.labels.Nodup) (coverage : ∀ i, i ∈ t.labels) :
    LeafWords A k ≃ TreeObservations A t where
  toFun w := observationsFromWords w t
  invFun o i := (observationAt i t o).getD []
  left_inv := by
    intro w
    funext i
    simp [observationAt_read, coverage i]
  right_inv := by
    intro o
    apply observationsFromWords_determined t unique
    intro i present
    have hasValue := (observationAt_present t o i).2 present
    cases h : observationAt i t o with
    | none => simp [h] at hasValue
    | some val => simp [h]

private def observationWeight {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock : ℝ) (clean : Bool) :
    (t : Tree k) → TreeObservations A t → Word A → ℝ
  | .leaf _, w, x => if x = w then 1 else 0
  | .branch sl l sr r, o, x =>
      (∑' y : Word A, branchWeight p clean l (clock * sl) x y *
        observationWeight p clock clean l o.1 y) *
      (∑' y : Word A, branchWeight p clean r (clock * sr) x y *
        observationWeight p clock clean r o.2 y)

private theorem observationWeight_read {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock : ℝ) (clean : Bool) (t : Tree k)
    (w : LeafWords A k) (x : Word A) :
    observationWeight p clock clean t (observationsFromWords w t) x =
      treeFromWord p clock clean w t x := by
  induction t generalizing x with
  | leaf i => by_cases eq : x = w i <;> simp [observationWeight, observationsFromWords, treeFromWord, eq]
  | branch sl l sr r ihl ihr => simp [observationWeight, observationsFromWords, treeFromWord, ihl, ihr]

private def observationPower {A : Type} {k : ℕ} (u : Fin k → ℝ) :
    (t : Tree k) → TreeObservations A t → ℝ
  | .leaf i, w => (u i)^w.length
  | .branch _ l _ r, w => observationPower u l w.1 * observationPower u r w.2

private theorem observationPower_read {A : Type} {k : ℕ} (t : Tree k)
    (u : Fin k → ℝ) (w : LeafWords A k) :
    observationPower u t (observationsFromWords w t) = (t.labels.map (fun i => (u i)^(w i).length)).prod := by
  induction t with
  | leaf i => simp [Tree.labels, observationPower, observationsFromWords]
  | branch sl l sr r ihl ihr =>
    simp [Tree.labels, observationPower, observationsFromWords, List.prod_append, ihl, ihr]

private theorem unit_mul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  exact (mul_le_of_le_one_right hx.1 hy.2).trans hx.2

private theorem unit_pow {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    x^n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨pow_nonneg hx.1 _, by simpa using pow_le_pow_left₀ hx.1 hx.2 n⟩

private theorem immortalPGF_range {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    immortalPGF p s u ∈ Set.Icc (0:ℝ) 1 := by
  let beta := rho p * emptyBlock p s
  have bounds : 0 ≤ beta ∧ beta < 1 := beta_range p hp s hs
  have product : beta*u ≤ beta := by simpa using mul_le_mul_of_nonneg_left hu.2 bounds.1
  have den : 0 < 1-beta*u := by linarith [bounds.2]
  exact ⟨div_nonneg (sub_nonneg.mpr bounds.2.le) den.le, (div_le_one den).mpr (by linarith)⟩

private theorem mortalPGF_range {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    mortalPGF p s u ∈ Set.Icc (0:ℝ) 1 := by
  let d := emptyBlock p s
  have dBounds : d ∈ Set.Icc (0:ℝ) 1 := emptyBlock_range p hp s hs
  have product := unit_mul hu (immortalPGF_range p hp s u hs hu)
  have sumNonneg := add_nonneg dBounds.1 (mul_nonneg (sub_nonneg.mpr dBounds.2) product.1)
  have sumLe := mul_le_mul_of_nonneg_left product.2 (sub_nonneg.mpr dBounds.2)
  change 0 ≤ mortalPGF p s u ∧ mortalPGF p s u ≤ 1
  change 0 ≤ d + (1-d)*u*immortalPGF p s u ∧ d + (1-d)*u*immortalPGF p s u ≤ 1
  constructor
  · simpa [mul_assoc] using sumNonneg
  · nlinarith

private def branchMortalPGF {A : Type} {k : ℕ} (p : Parameters A) (clean : Bool) :
    Tree k → ℝ → ℝ → ℝ
  | .leaf _, s, u => if clean then emptyBlock p s else mortalPGF p s u
  | .branch _ _ _ _, s, u => mortalPGF p s u

private theorem branchMortalPGF_range {A : Type} [Fintype A] {k : ℕ} (p : Parameters A)
    (hp : p.Valid) (clean : Bool) (t : Tree k) (s u : ℝ) (hs : 0 ≤ s)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    branchMortalPGF p clean t s u ∈ Set.Icc (0:ℝ) 1 := by
  cases t with
  | leaf i =>
    cases clean
    · exact mortalPGF_range p hp s u hs hu
    · exact emptyBlock_range p hp s hs
  | branch sl l sr r => exact mortalPGF_range p hp s u hs hu

private theorem branchWeight_nonnegative {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clean : Bool) (t : Tree k) (s : ℝ) (hs : 0 ≤ s)
    (x y : Word A) : 0 ≤ branchWeight p clean t s x y := by
  cases t with
  | leaf i =>
    cases clean
    · exact edge_nonneg p hp s hs x y
    · exact mul_nonneg (pow_nonneg (emptyBlock_range p hp s hs).1 _) (immortalBlock_nonneg p hp s hs y)
  | branch sl l sr r => exact edge_nonneg p hp s hs x y

private theorem branchWord_pgf {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clean : Bool) (t : Tree k) (s u : ℝ) (hs : 0 ≤ s)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (x : Word A) :
    HasSum (fun y => branchWeight p clean t s x y * u^y.length)
      (immortalPGF p s u * (branchMortalPGF p clean t s u)^x.length) := by
  cases t with
  | leaf i =>
    cases clean
    · exact edge_length_pgf p hp s u hs hu x
    · have im : HasSum (fun y => immortalBlock p s y * u^y.length) (immortalPGF p s u) :=
        immortal_word_pgf p hp s u hs hu
      change HasSum (fun y => (emptyBlock p s ^ x.length * immortalBlock p s y) * u^y.length)
        (immortalPGF p s u * emptyBlock p s ^ x.length)
      rw [mul_comm (immortalPGF p s u)]
      simpa only [mul_assoc] using im.mul_left (emptyBlock p s ^ x.length)
  | branch sl l sr r => exact edge_length_pgf p hp s u hs hu x

private theorem branchWeight_summable {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clean : Bool) (t : Tree k) (s : ℝ) (hs : 0 ≤ s)
    (x : Word A) : Summable (branchWeight p clean t s x) := by
  simpa using (branchWord_pgf p hp clean t s 1 hs (by norm_num) x).summable

private theorem observationWeight_nonneg {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock) (clean : Bool)
    (t : Tree k) (ht : t.positiveTimes) (o : TreeObservations A t) (x : Word A) :
    0 ≤ observationWeight p clock clean t o x := by
  induction t generalizing x with
  | leaf i =>
    simp only [observationWeight]
    split <;> norm_num
  | branch sl l sr r ihl ihr =>
    obtain ⟨hl, hr, lp, rp⟩ := ht
    unfold observationWeight
    apply mul_nonneg
    · exact tsum_nonneg (fun y => mul_nonneg
        (branchWeight_nonnegative p hp clean l _ (mul_nonneg hc hl.le) x y) (ihl lp o.1 y))
    · exact tsum_nonneg (fun y => mul_nonneg
        (branchWeight_nonnegative p hp clean r _ (mul_nonneg hc hr.le) x y) (ihr rp o.2 y))

private theorem observationPower_nonneg {A : Type} {k : ℕ} (u : Fin k → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (t : Tree k) (o : TreeObservations A t) :
    0 ≤ observationPower u t o := by
  induction t with
  | leaf i => exact pow_nonneg (hu i).1 _
  | branch sl l sr r ihl ihr => exact mul_nonneg (ihl o.1) (ihr o.2)

private theorem nonnegative_mix_hasSum {X Y : Type} (K : X → ℝ) (f : X → Y → ℝ)
    (g : X → ℝ) (nnK : ∀ x, 0 ≤ K x) (nnF : ∀ x y, 0 ≤ f x y)
    (bounded : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (kSum : Summable K)
    (rows : ∀ x, HasSum (f x) (g x)) :
    HasSum (fun y => ∑' x, K x * f x y) (∑' x, K x * g x) := by
  let J (xy : X × Y) := K xy.1 * f xy.1 xy.2
  have nonneg (xy : X × Y) : 0 ≤ J xy := mul_nonneg (nnK _) (nnF _ _)
  have rows' (x : X) : HasSum (fun y => J (x,y)) (K x * g x) := (rows x).mul_left (K x)
  have weighted : Summable (fun x => K x * g x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (nnK x) (bounded x).1)
      (fun x => mul_le_of_le_one_right (nnK x) (bounded x).2) kSum
  have summable : Summable J := (summable_prod_of_nonneg nonneg).2
    ⟨fun x => (rows' x).summable, weighted.congr (fun x => (rows' x).tsum_eq.symm)⟩
  have swapped : Summable (fun y : Y => ∑' x : X, J (x,y)) := summable.prod_symm.prod
  have total := swapped.hasSum
  have flip : (∑' y : Y, ∑' x : X, J (x,y)) = ∑' x : X, ∑' y : Y, J (x,y) :=
    Summable.tsum_comm summable
  rw [flip] at total
  simpa only [fun x => (rows' x).tsum_eq] using total

private def treeMoment {A : Type} {k : ℕ} (p : Parameters A) (clock : ℝ) (clean : Bool)
    (u : Fin k → ℝ) : Tree k → ℝ × ℝ
  | .leaf i => (1, u i)
  | .branch sl l sr r =>
    let left := treeMoment p clock clean u l
    let right := treeMoment p clock clean u r
    (left.1 * immortalPGF p (clock * sl) left.2 * (right.1 * immortalPGF p (clock * sr) right.2),
      branchMortalPGF p clean l (clock * sl) left.2 * branchMortalPGF p clean r (clock * sr) right.2)

private theorem treeMoment_range {A : Type} [Fintype A] {k : ℕ} (p : Parameters A)
    (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock) (clean : Bool)
    (u : Fin k → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (t : Tree k) (ht : t.positiveTimes) :
    (treeMoment p clock clean u t).1 ∈ Set.Icc (0:ℝ) 1 ∧
      (treeMoment p clock clean u t).2 ∈ Set.Icc (0:ℝ) 1 := by
  induction t with
  | leaf i => exact ⟨⟨zero_le_one,le_rfl⟩, hu i⟩
  | branch sl l sr r ihl ihr =>
    obtain ⟨hl, hr, lp, rp⟩ := ht
    obtain ⟨ll,lu⟩ := ihl lp
    obtain ⟨rr,ru⟩ := ihr rp
    have lTime := mul_nonneg hc hl.le
    have rTime := mul_nonneg hc hr.le
    exact ⟨unit_mul (unit_mul ll (immortalPGF_range p hp _ _ lTime lu))
      (unit_mul rr (immortalPGF_range p hp _ _ rTime ru)),
      unit_mul (branchMortalPGF_range p hp clean l _ _ lTime lu)
        (branchMortalPGF_range p hp clean r _ _ rTime ru)⟩

private theorem treeObservation_pgf {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock) (clean : Bool)
    (u : Fin k → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (t : Tree k) (ht : t.positiveTimes)
    (x : Word A) :
    HasSum (fun o : TreeObservations A t =>
      observationWeight p clock clean t o x * observationPower u t o)
      ((treeMoment p clock clean u t).1 * (treeMoment p clock clean u t).2 ^ x.length) := by
  induction t generalizing x with
  | leaf i =>
    let term (o : Word A) := observationWeight p clock clean (.leaf i) o x *
      observationPower u (.leaf i) o
    have zero : ∀ o ∉ ({x} : Finset (Word A)), term o = 0 := by
      intro o ho
      simp [term, observationWeight, Finset.notMem_singleton.mp ho, Ne.symm]
    have finite : HasSum term (∑ o ∈ ({x} : Finset (Word A)), term o) :=
      hasSum_sum_of_ne_finset_zero zero
    change HasSum (fun o : Word A => observationWeight p clock clean (.leaf i) o x *
      observationPower u (.leaf i) o) _
    convert finite using 1
    simp [term, observationWeight, observationPower, treeMoment]
  | branch sl l sr r ihl ihr =>
    obtain ⟨hl, hr, lp, rp⟩ := ht
    have localExpectation (sub : Tree k) (s : ℝ) (hn : 0 ≤ s) (positive : sub.positiveTimes)
        (ih : ∀ y : Word A, HasSum (fun obs =>
            observationWeight p clock clean sub obs y * observationPower u sub obs)
            ((treeMoment p clock clean u sub).1 * (treeMoment p clock clean u sub).2^y.length)) :
        HasSum (fun obs : TreeObservations A sub =>
          (∑' y, branchWeight p clean sub s x y * observationWeight p clock clean sub obs y) *
            observationPower u sub obs)
          ((treeMoment p clock clean u sub).1 * immortalPGF p s (treeMoment p clock clean u sub).2 *
            (branchMortalPGF p clean sub s (treeMoment p clock clean u sub).2)^x.length) := by
      let c := (treeMoment p clock clean u sub).1
      let v := (treeMoment p clock clean u sub).2
      have ⟨coefB, argB⟩ := treeMoment_range p hp clock hc clean u hu sub positive
      have series := nonnegative_mix_hasSum (branchWeight p clean sub s x)
        (fun y obs => observationWeight p clock clean sub obs y * observationPower u sub obs)
        (fun y => c * v^y.length) (branchWeight_nonnegative p hp clean sub s hn x)
        (fun y obs => mul_nonneg (observationWeight_nonneg p hp clock hc clean sub positive obs y)
          (observationPower_nonneg u hu sub obs)) (fun y => unit_mul coefB (unit_pow argB y.length))
        (branchWeight_summable p hp clean sub s hn x) ih
      have calcMass : (∑' y : Word A, branchWeight p clean sub s x y * (c * v^y.length)) =
          c * immortalPGF p s v * (branchMortalPGF p clean sub s v)^x.length := by
        have each (y : Word A) : branchWeight p clean sub s x y * (c * v^y.length)
            = c * (branchWeight p clean sub s x y * v^y.length) := by ring
        simp_rw [each, tsum_mul_left, (branchWord_pgf p hp clean sub s v hn argB x).tsum_eq, mul_assoc]
      rw [calcMass] at series
      have each (obs : TreeObservations A sub) :
          (∑' y, branchWeight p clean sub s x y *
            (observationWeight p clock clean sub obs y * observationPower u sub obs)) =
          (∑' y, branchWeight p clean sub s x y * observationWeight p clock clean sub obs y) *
              observationPower u sub obs := by rw [← tsum_mul_right]; simp only [mul_assoc]
      simpa only [each] using series
    have left := localExpectation l (clock*sl) (mul_nonneg hc hl.le) lp (fun y => ihl lp y)
    have right := localExpectation r (clock*sr) (mul_nonneg hc hr.le) rp (fun y => ihr rp y)
    have two := nonneg_product_hasSum _ _
      (fun o : TreeObservations A l => mul_nonneg
        (tsum_nonneg (fun y => mul_nonneg
          (branchWeight_nonnegative p hp clean l _ (mul_nonneg hc hl.le) x y)
          (observationWeight_nonneg p hp clock hc clean l lp o y)))
        (observationPower_nonneg u hu l o))
      (fun o : TreeObservations A r => mul_nonneg
        (tsum_nonneg (fun y => mul_nonneg
          (branchWeight_nonnegative p hp clean r _ (mul_nonneg hc hr.le) x y)
          (observationWeight_nonneg p hp clock hc clean r rp o y)))
        (observationPower_nonneg u hu r o)) _ _ left right
    change HasSum (fun obs : TreeObservations A l × TreeObservations A r =>
      observationWeight p clock clean (.branch sl l sr r) obs x *
        observationPower u (.branch sl l sr r) obs) _
    convert two using 1
    · funext obs
      simp only [observationWeight, observationPower]
      ring
    · simp only [treeMoment, mul_pow]
      ring

private def pgfDen (r z u : ℝ) : ℝ := (1-r*u) - r*z*(1-u)
private def pgfNum (r z u : ℝ) : ℝ := (1-r*u) - z*(1-u)

private theorem pgfDen_pos (r z u : ℝ) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < pgfDen r z u := by
  unfold pgfDen
  calc
    0 < 1-r + r*(1-z)*(1-u) := add_pos_of_pos_of_nonneg (sub_pos.mpr hr.2)
      (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hz.2)) (sub_nonneg.mpr hu.2))
    _ = _ := by ring

private theorem decay_add {A : Type} (p : Parameters A) (s t : ℝ) :
    decay p (s+t) = decay p s * decay p t := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

private theorem pgf_forms {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    immortalPGF p s u = (1-rho p) / pgfDen (rho p) (decay p s) u ∧
    mortalPGF p s u = pgfNum (rho p) (decay p s) u / pgfDen (rho p) (decay p s) u := by
  let r := rho p
  let z := decay p s
  have D1 : 0 < 1-r*z := mortality_denominator_pos p hp s hs
  have D2 : 0 < pgfDen r z u := pgfDen_pos r z u
    ⟨(rho_range p hp).1.le,(rho_range p hp).2⟩
    ⟨(decay_range p hp s hs).1.le,(decay_range p hp s hs).2⟩ hu
  have d : emptyBlock p s = (1-z)/(1-r*z) := rfl
  have h1 : (1-r*emptyBlock p s) * (1-r*z) = 1-r := by
    rw [d]
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ D1.ne']
    ring
  have h2 : (1-r*emptyBlock p s*u) * (1-r*z) = pgfDen r z u := by
    rw [d]
    unfold pgfDen
    calc
      _ = (1-r*z) - r*((1-z)/(1-r*z)*(1-r*z))*u := by ring
      _ = _ := by rw [div_mul_cancel₀ _ D1.ne']; ring
  have h : immortalPGF p s u = (1-r)/pgfDen r z u := by
    change (1-r*emptyBlock p s)/(1-r*emptyBlock p s*u) = _
    rw [← h1, ← h2, mul_div_mul_right _ _ D1.ne']
  refine ⟨h, ?_⟩
  change emptyBlock p s + (1-emptyBlock p s)*u*immortalPGF p s u = pgfNum r z u / pgfDen r z u
  rw [d, h]
  apply (eq_div_iff D2.ne').2
  rw [add_mul]
  have eq : (1 - (1-z)/(1-r*z))*u*((1-r)/pgfDen r z u)*pgfDen r z u =
      (1 - (1-z)/(1-r*z))*u*(1-r) := by
    rw [mul_assoc ((1 - (1-z)/(1-r*z))*u), div_mul_cancel₀ _ D2.ne']
  rw [eq]
  apply (mul_left_cancel₀ D1.ne')
  rw [mul_add]
  have mul1 : (1-r*z) * ((1-z)/(1-r*z) * pgfDen r z u) =
      (1-z)*pgfDen r z u := by
    rw [← mul_assoc, mul_comm (1-r*z), div_mul_cancel₀ _ D1.ne']
  have mul2 : (1-r*z) * ((1 - (1-z)/(1-r*z))*u*(1-r)) =
      ((1-r*z)-(1-z))*u*(1-r) := by
    have cancel : (1-r*z) * (1-(1-z)/(1-r*z)) = (1-r*z)-(1-z) := by
      rw [mul_sub, mul_one, mul_comm (1-r*z), div_mul_cancel₀ _ D1.ne']
    calc
      _ = ((1-r*z) * (1-(1-z)/(1-r*z))) * u * (1-r) := by ring
      _ = _ := by rw [cancel]
  rw [mul1,mul2]
  unfold pgfNum pgfDen
  ring

private theorem pgfDen_prod (r z₁ z₂ u : ℝ) :
    (pgfDen r z₂ u - r * pgfNum r z₂ u) -
      r*z₁*(pgfDen r z₂ u - pgfNum r z₂ u)
      = (1-r)*pgfDen r (z₁*z₂) u := by
  unfold pgfDen pgfNum
  ring

private theorem pgfNum_prod (r z₁ z₂ u : ℝ) :
    (pgfDen r z₂ u - r * pgfNum r z₂ u) -
      z₁*(pgfDen r z₂ u - pgfNum r z₂ u)
      = (1-r)*pgfNum r (z₁*z₂) u := by
  unfold pgfDen pgfNum
  ring

private theorem pgf_compose {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    immortalPGF p s (mortalPGF p t u) * immortalPGF p t u = immortalPGF p (s+t) u ∧
    mortalPGF p s (mortalPGF p t u) = mortalPGF p (s+t) u := by
  let r := rho p
  let z₁ := decay p s
  let z₂ := decay p t
  let v := mortalPGF p t u
  have hr : r ∈ Set.Ico (0:ℝ) 1 := ⟨(rho_range p hp).1.le,(rho_range p hp).2⟩
  have vz : v ∈ Set.Icc (0:ℝ) 1 := mortalPGF_range p hp t u ht hu
  have h₁ := pgf_forms p hp s v hs vz
  have h₂ := pgf_forms p hp t u ht hu
  have h3 := pgf_forms p hp (s+t) u (add_nonneg hs ht) hu
  have D1 : 0 < pgfDen r z₁ v := pgfDen_pos r z₁ v hr
    ⟨(decay_range p hp s hs).1.le,(decay_range p hp s hs).2⟩ vz
  have D2 : 0 < pgfDen r z₂ u := pgfDen_pos r z₂ u hr
    ⟨(decay_range p hp t ht).1.le,(decay_range p hp t ht).2⟩ hu
  have D12 : 0 < pgfDen r (z₁*z₂) u := pgfDen_pos r (z₁*z₂) u hr (unit_mul
    ⟨(decay_range p hp s hs).1.le,(decay_range p hp s hs).2⟩
    ⟨(decay_range p hp t ht).1.le,(decay_range p hp t ht).2⟩) hu
  have formula : v * pgfDen r z₂ u = pgfNum r z₂ u := by
    change mortalPGF p t u * pgfDen r z₂ u = _
    rw [h₂.2, div_mul_cancel₀ _ D2.ne']
  have den : pgfDen r z₁ v * pgfDen r z₂ u = (1-r)*pgfDen r (z₁*z₂) u := by
    calc
      _ = (pgfDen r z₂ u - r*(v*pgfDen r z₂ u)) -
          r*z₁*(pgfDen r z₂ u-v*pgfDen r z₂ u) := by unfold pgfDen; ring
      _ = _ := by rw [formula, pgfDen_prod]
  have num : pgfNum r z₁ v * pgfDen r z₂ u = (1-r)*pgfNum r (z₁*z₂) u := by
    calc
      _ = (pgfDen r z₂ u - r*(v*pgfDen r z₂ u)) -
          z₁*(pgfDen r z₂ u-v*pgfDen r z₂ u) := by unfold pgfNum; ring
      _ = _ := by rw [formula, pgfNum_prod]
  have r1 : 1-r ≠ 0 := (sub_pos.mpr hr.2).ne'
  change immortalPGF p s v * immortalPGF p t u = _ ∧ mortalPGF p s v = _
  constructor
  · rw [h₁.1,h₂.1,h3.1,decay_add,div_mul_div_comm]
    change (1-r)*(1-r)/(pgfDen r z₁ v*pgfDen r z₂ u) = (1-r)/pgfDen r (z₁*z₂) u
    rw [den,mul_div_mul_left _ _ r1]
  · rw [h₁.2,h3.2,decay_add]
    change pgfNum r z₁ v/pgfDen r z₁ v = pgfNum r (z₁*z₂) u/pgfDen r (z₁*z₂) u
    calc
      _ = (pgfNum r z₁ v * pgfDen r z₂ u)/(pgfDen r z₁ v * pgfDen r z₂ u) :=
        (mul_div_mul_right _ _ D2.ne').symm
      _ = _ := by rw [num,den,mul_div_mul_left _ _ r1]

private def stationaryPGF {A : Type} (p : Parameters A) (u : ℝ) :=
  (1-rho p)/(1-rho p*u)

private def integratedMoment {A : Type} {k : ℕ} (p : Parameters A) (clock : ℝ) (clean : Bool)
    (u : Fin k → ℝ) (t : Tree k) :=
  (treeMoment p clock clean u t).1 * stationaryPGF p (treeMoment p clock clean u t).2

private theorem listProduct_to_finset {α : Type} [DecidableEq α]
    (f : α → ℝ) (xs : List α) (unique : xs.Nodup) :
    (xs.map f).prod = ∏ i ∈ xs.toFinset, f i := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨absent, restUnique⟩ := List.nodup_cons.mp unique
    simp [List.toFinset_cons, ih restUnique, Finset.prod_insert, absent]

private theorem zoneWord_moment {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (clean : Bool)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ clock)
    (u : Fin k → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun w : LeafWords A k =>
      (∑' x, stationary p x * treeFromWord p clock clean w t x) * ∏ i, (u i)^(w i).length)
      (integratedMoment p clock clean u t) := by
  classical
  let c := (treeMoment p clock clean u t).1
  let v := (treeMoment p clock clean u t).2
  let E : LeafWords A k ≃ TreeObservations A t := treeObservationEquiv t ht.2.1 ht.2.2.1
  have hPositive := ht.2.2.2
  obtain ⟨coefB, argB⟩ := treeMoment_range p hp clock hc clean u hu t hPositive
  have mixed := nonnegative_mix_hasSum (stationary p)
    (fun x o => observationWeight p clock clean t o x * observationPower u t o)
    (fun x => c*v^x.length) (stationary_nonneg p hp)
    (fun x o => mul_nonneg (observationWeight_nonneg p hp clock hc clean t hPositive o x)
      (observationPower_nonneg u hu t o))
    (fun x => unit_mul coefB (unit_pow argB x.length)) (stationary_word_hasSum p hp).summable
    (treeObservation_pgf p hp clock hc clean u hu t hPositive)
  have weighted : (∑' x : Word A, stationary p x * (c*v^x.length)) =
      c * stationaryPGF p v := by
    have each (x : Word A) : stationary p x * (c*v^x.length)
        = c * (stationary p x * v^x.length) := by ring
    simp_rw [each, tsum_mul_left, (stationary_word_pgf p hp v argB).tsum_eq, stationaryPGF]
  rw [weighted] at mixed
  have transported := E.hasSum_iff.mpr mixed
  have cover : t.labels.toFinset = Finset.univ := by ext i; simp [ht.2.2.1 i]
  have transport (w : LeafWords A k) :
      (∑' x, stationary p x * (observationWeight p clock clean t (E w) x *
        observationPower u t (E w))) =
      (∑' x, stationary p x * treeFromWord p clock clean w t x) * ∏ i, (u i)^(w i).length := by
    change (∑' x, stationary p x * (observationWeight p clock clean t (observationsFromWords w t) x *
      observationPower u t (observationsFromWords w t))) = _
    rw [observationPower_read, listProduct_to_finset _ _ ht.2.1, cover, ← tsum_mul_right]
    simp only [observationWeight_read, mul_assoc]
  change HasSum (fun w : LeafWords A k => ∑' x, stationary p x *
    (observationWeight p clock clean t (E w) x * observationPower u t (E w)))
    (c * stationaryPGF p v) at transported
  simp only [transport] at transported
  exact transported

private theorem pgf_ones {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) : immortalPGF p s 1 = 1 ∧ mortalPGF p s 1 = 1 := by
  have h : immortalPGF p s 1 = 1 := by simp [immortalPGF, (sub_pos.mpr (beta_range p hp s hs).2).ne']
  exact ⟨h, by simp [mortalPGF, h]⟩

private theorem branchMortalPGF_plain {A : Type} {k : ℕ} (p : Parameters A) (t : Tree k) (s u : ℝ) :
    branchMortalPGF p false t s u = mortalPGF p s u := by cases t <;> rfl

private theorem treeMoment_neutral {A : Type} [Fintype A] {k : ℕ} (p : Parameters A)
    (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock)
    (u : Fin k → ℝ) (t : Tree k) (ht : t.positiveTimes) (neutral : ∀ i ∈ t.labels, u i = 1) :
    treeMoment p clock false u t = (1,1) := by
  induction t with
  | leaf i =>
    have value := neutral i (by simp [Tree.labels])
    simp [treeMoment, value]
  | branch sl l sr r ihl ihr =>
    obtain ⟨slpos, srpos, hl, hr⟩ := ht
    have la := ihl hl (fun i hi => neutral i (List.mem_append_left _ hi))
    have ra := ihr hr (fun i hi => neutral i (List.mem_append_right _ hi))
    simp [treeMoment, la, ra, branchMortalPGF_plain,
      (pgf_ones p hp (clock*sl) (mul_nonneg hc slpos.le)).1,
      (pgf_ones p hp (clock*sl) (mul_nonneg hc slpos.le)).2,
      (pgf_ones p hp (clock*sr) (mul_nonneg hc srpos.le)).1,
      (pgf_ones p hp (clock*sr) (mul_nonneg hc srpos.le)).2]

private theorem zoneMass_hasSum {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ clock) :
    HasSum (zoneMass t p clock) 1 := by
  have h := zoneWord_moment t p clock false ht hp hc (fun _ => 1) (fun _ => by norm_num)
  have neutral := treeMoment_neutral p hp clock hc (fun _ => 1) t ht.2.2.2 (fun _ _ => rfl)
  rw [show integratedMoment p clock false (fun _ => 1) t = 1 by
    unfold integratedMoment
    rw [neutral]
    simp [stationaryPGF, (sub_pos.mpr (rho_range p hp).2).ne']] at h
  change HasSum (fun w : LeafWords A k => zoneMass t p clock w) 1
  simpa [zoneMass] using h

private theorem zoneMass_nonnegative {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ clock) (w : LeafWords A k) :
    0 ≤ zoneMass t p clock w := by
  unfold zoneMass
  apply tsum_nonneg
  intro x
  rw [← observationWeight_read p clock false]
  exact mul_nonneg (stationary_nonneg p hp x)
    (observationWeight_nonneg p hp clock hc false t ht.2.2.2 _ x)

private theorem pushforward_expectation {X Y : Type} [DecidableEq Y]
    (F : X → Y) (p : Law X) (test : Y → ℝ) (pSum : Summable p)
    (pSign : ∀ x, 0 ≤ p x) (bounds : ∀ y, test y ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun y => pushforward F p y * test y) (∑' x, p x * test (F x)) := by
  let g (x : X) (y : Y) : ℝ := if F x = y then test y else 0
  have each (x : X) : HasSum (g x) (test (F x)) := by
    have h : ∀ y ∉ ({F x} : Finset Y), g x y = 0 := by
      intro y hy
      simp [g, Ne.symm (Finset.notMem_singleton.mp hy)]
    have h' : HasSum (g x) (∑ y ∈ ({F x} : Finset Y), g x y) := hasSum_sum_of_ne_finset_zero h
    simpa [g] using h'
  have nn (x : X) (y : Y) : 0 ≤ g x y := by
    unfold g
    split
    · exact (bounds y).1
    · exact le_rfl
  have result := nonnegative_mix_hasSum p g (fun x => test (F x)) pSign nn (fun x => bounds (F x)) pSum each
  have form (y : Y) : (∑' x, p x * g x y) = pushforward F p y * test y := by
    unfold pushforward
    rw [← tsum_mul_right]
    apply tsum_congr
    intro x
    by_cases eq : F x = y <;> simp [g, eq]
  simpa only [form] using result

private def pairArguments {k : ℕ} (i j : Fin k) (u v : ℝ) (l : Fin k) :=
  if l = i then u else if l = j then v else 1

private theorem pairArguments_unit {k : ℕ} (i j : Fin k) (u v : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ∀ l, pairArguments i j u v l ∈ Set.Icc (0:ℝ) 1 := by
  intro l
  unfold pairArguments
  split
  · exact hu
  split
  · exact hv
  · exact ⟨zero_le_one, le_rfl⟩

private theorem pairArguments_prod {A : Type} {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    (u v : ℝ) (w : LeafWords A k) :
    (∏ l, (pairArguments i j u v l)^(w l).length) = u^(w i).length * v^(w j).length := by
  let f (l : Fin k) := (pairArguments i j u v l)^(w l).length
  classical
  have restricted : (∏ l ∈ ({i,j} : Finset (Fin k)), f l) = ∏ l, f l := by
    apply Finset.prod_subset (by simp)
    intro l _ outside
    have nei : l ≠ i := fun eq => outside (by simp [eq])
    have nej : l ≠ j := fun eq => outside (by simp [eq])
    simp [f, pairArguments, nei, nej]
  change (∏ l, f l) = _
  rw [← restricted, Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
  simp [f, pairArguments, Ne.symm hij]

private theorem pairLengthPGF_boundary {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (i j : Fin k) (u v : ℝ)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ clock) (hij : i ≠ j)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    lengthPGF (pairMass i j (zoneMass t p clock)) u v =
      integratedMoment p clock false (pairArguments i j u v) t := by
  let test (x : Word A × Word A) := u^x.1.length * v^x.2.length
  have push := pushforward_expectation (fun w : LeafWords A k => (w i,w j))
    (zoneMass t p clock) test (zoneMass_hasSum t p clock ht hp hc).summable
    (zoneMass_nonnegative t p clock ht hp hc)
    (fun xy => unit_mul (unit_pow hu xy.1.length) (unit_pow hv xy.2.length))
  unfold lengthPGF pairMass
  have kernel (xy : Word A × Word A) : pushforward (fun w : LeafWords A k => (w i,w j))
      (zoneMass t p clock) xy * u^xy.1.length * v^xy.2.length =
      pushforward (fun w : LeafWords A k => (w i,w j)) (zoneMass t p clock) xy * test xy := by
    unfold test
    ring
  simp_rw [kernel, push.tsum_eq]
  have h := zoneWord_moment t p clock false ht hp hc (pairArguments i j u v) (pairArguments_unit i j u v hu hv)
  simp_rw [pairArguments_prod i j hij u v] at h
  exact h.tsum_eq

private def momentTransport {A : Type} (p : Parameters A) (s : ℝ) (M : ℝ × ℝ) :=
  (immortalPGF p s M.2 * M.1, mortalPGF p s M.2)

private def momentProduct (a b : ℝ × ℝ) := (a.1*b.1, a.2*b.2)

private theorem momentProduct_one (a : ℝ × ℝ) :
    momentProduct a (1,1) = a ∧ momentProduct (1,1) a = a := by simp [momentProduct]

private theorem momentTransport_one {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) : momentTransport p s (1,1) = (1,1) := by
  simp [momentTransport, (pgf_ones p hp s hs).1, (pgf_ones p hp s hs).2]

private theorem treeMoment_branch {A : Type} {k : ℕ} (p : Parameters A)
    (clock sl sr : ℝ) (u : Fin k → ℝ) (l r : Tree k) :
    treeMoment p clock false u (.branch sl l sr r) =
      momentProduct (momentTransport p (clock*sl) (treeMoment p clock false u l))
        (momentTransport p (clock*sr) (treeMoment p clock false u r)) := by
  simp only [treeMoment, momentProduct, momentTransport, branchMortalPGF_plain]
  congr 1
  ring

private theorem route_present {k : ℕ} (t : Tree k) (i : Fin k) :
    (t.route i).isSome ↔ i ∈ t.labels := by
  induction t with
  | leaf j => by_cases eq : i = j <;> simp [Tree.route, Tree.labels, eq]
  | branch sl l sr r ihl ihr =>
    cases h : l.route i with
    | some path =>
      simp [h] at ihl
      simp [Tree.route, h, Tree.labels, ihl]
    | none =>
      simp [h] at ihl
      simp [Tree.route, h, Tree.labels, ihl, ← ihr]

private theorem route_no_label {k : ℕ} (t : Tree k) (i : Fin k) (absent : i ∉ t.labels) :
    t.route i = none := by
  cases h : t.route i with
  | none => rfl
  | some route =>
    have existsRoute : (t.route i).isSome := by simp [h]
    exact False.elim (absent ((route_present t i).1 existsRoute))

private def routeLength {k : ℕ} (t : Tree k) (i : Fin k) :=
  (((t.route i).getD []).map Prod.snd).sum

private theorem routeLength_nonneg {k : ℕ} (t : Tree k) (ht : t.positiveTimes)
    (i : Fin k) : 0 ≤ routeLength t i := by
  induction t with
  | leaf j => by_cases eq : i = j <;> simp [routeLength, Tree.route, eq]
  | branch sl l sr r ihl ihr =>
    obtain ⟨slP,srP,hl,hr⟩ := ht
    have left := ihl hl
    have right := ihr hr
    cases h : l.route i with
    | some path =>
      simp [routeLength, Tree.route, h] at left ⊢
      linarith
    | none =>
      cases h' : r.route i with
      | none => simp [routeLength, Tree.route, h, h']
      | some path =>
        simp [routeLength, Tree.route, h, h'] at right ⊢
        linarith

private theorem routeLength_left {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i : Fin k)
    (seen : i ∈ l.labels) :
    routeLength (.branch sl l sr r) i = sl + routeLength l i := by
  have someRoute := (route_present l i).2 seen
  cases h : l.route i with
  | none => simp [h] at someRoute
  | some path => simp [routeLength, Tree.route, h]

private theorem routeLength_right {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i : Fin k)
    (notLeft : i ∉ l.labels) (seen : i ∈ r.labels) :
    routeLength (.branch sl l sr r) i = sr + routeLength r i := by
  have someRoute := (route_present r i).2 seen
  cases h : r.route i with
  | none => simp [h] at someRoute
  | some path => simp [routeLength, Tree.route, h, route_no_label l i notLeft]

private theorem pgf_at_zero {A : Type} (p : Parameters A) (u : ℝ) :
    immortalPGF p 0 u = 1 ∧ mortalPGF p 0 u = u := by
  simp [immortalPGF, mortalPGF, emptyBlock, decay]

private theorem transport_along {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s t u : ℝ) (s1 : 0 ≤ s) (t1 : 0 ≤ t) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    momentTransport p s (immortalPGF p t u, mortalPGF p t u) =
      (immortalPGF p (s+t) u, mortalPGF p (s+t) u) :=
  Prod.ext (pgf_compose p hp s t u s1 t1 hu).1 (pgf_compose p hp s t u s1 t1 hu).2

private theorem tree_single_argument {A : Type} [Fintype A] {k : ℕ} (p : Parameters A)
    (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock) (t : Tree k) (positive : t.positiveTimes)
    (unique : t.labels.Nodup) (i : Fin k) (seen : i ∈ t.labels)
    (arg : Fin k → ℝ) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (isSingle : ∀ j ∈ t.labels, arg j = if j = i then u else 1) :
    treeMoment p clock false arg t =
      (immortalPGF p (clock * routeLength t i) u, mortalPGF p (clock * routeLength t i) u) := by
  induction t with
  | leaf j =>
    have ij : i = j := by simpa [Tree.labels] using seen
    subst j
    have value := isSingle i (by simp [Tree.labels])
    simp [treeMoment, routeLength, Tree.route, value, (pgf_at_zero p u).1, (pgf_at_zero p u).2]
  | branch sl l sr r ihl ihr =>
    obtain ⟨slP,srP,hl,hr⟩ := positive
    change (l.labels ++ r.labels).Nodup at unique
    obtain ⟨ln, rn, disj⟩ := List.nodup_append.mp unique
    rw [Tree.labels, List.mem_append] at seen
    rw [treeMoment_branch]
    rcases seen with left | right
    · have outsideR : i ∉ r.labels := fun h => disj i left i h rfl
      have lhs := ihl hl ln left (fun j hj => isSingle j (List.mem_append_left _ hj))
      have rhs := treeMoment_neutral p hp clock hc arg r hr (fun j hj => by
        have ne : j ≠ i := fun eq => outsideR (eq ▸ hj)
        simpa [ne] using isSingle j (List.mem_append_right _ hj))
      rw [lhs,rhs,momentTransport_one p hp _ (mul_nonneg hc srP.le), (momentProduct_one _).1]
      rw [transport_along p hp _ _ _ (mul_nonneg hc slP.le)
        (mul_nonneg hc (routeLength_nonneg l hl i)) hu, routeLength_left sl sr l r i left, mul_add]
    · have outsideL : i ∉ l.labels := fun h => disj i h i right rfl
      have rhs := ihr hr rn right (fun j hj => isSingle j (List.mem_append_right _ hj))
      have lhs := treeMoment_neutral p hp clock hc arg l hl (fun j hj => by
        have ne : j ≠ i := fun eq => outsideL (eq ▸ hj)
        simpa [ne] using isSingle j (List.mem_append_left _ hj))
      rw [lhs,rhs,momentTransport_one p hp _ (mul_nonneg hc slP.le), (momentProduct_one _).2]
      rw [transport_along p hp _ _ _ (mul_nonneg hc srP.le)
        (mul_nonneg hc (routeLength_nonneg r hr i)) hu, routeLength_right sl sr l r i outsideL right, mul_add]

private theorem stationary_length_transport {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s u : ℝ) (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    immortalPGF p s u * stationaryPGF p (mortalPGF p s u) = stationaryPGF p u := by
  let r := rho p
  let z := decay p s
  have rBounds := rho_range p hp
  have huR : 0 < 1-r*u := by
    have mul : r*u ≤ r := by simpa using mul_le_mul_of_nonneg_left hu.2 rBounds.1.le
    linarith [rBounds.2]
  have denom : 0 < pgfDen r z u :=
    pgfDen_pos r z u ⟨rBounds.1.le,rBounds.2⟩
      ⟨(decay_range p hp s hs).1.le,(decay_range p hp s hs).2⟩ hu
  have R : (1-r*pgfNum r z u/pgfDen r z u) * pgfDen r z u = (1-r)*(1-r*u) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ denom.ne']
    unfold pgfNum pgfDen
    ring
  have forms := pgf_forms p hp s u hs hu
  unfold stationaryPGF
  rw [forms.1, forms.2, div_mul_div_comm]
  change (1-r)*(1-r)/(pgfDen r z u*(1-r*(pgfNum r z u/pgfDen r z u))) = (1-r)/(1-r*u)
  rw [mul_comm (pgfDen r z u), show 1-r*(pgfNum r z u/pgfDen r z u) =
    1-r*pgfNum r z u/pgfDen r z u by ring, R, mul_div_mul_left _ _ (sub_pos.mpr rBounds.2).ne']

private def pairFormula {A : Type} (p : Parameters A) (time u v : ℝ) :=
  (1-rho p)^2 / ((1-rho p*u)*(1-rho p*v) -
          rho p*decay p time*(1-u)*(1-v))

private theorem pairFormula_symm {A : Type} (p : Parameters A) (time u v : ℝ) :
    pairFormula p time u v = pairFormula p time v u := by
  unfold pairFormula
  congr 1
  ring

private theorem branchPair_formula {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s t u v : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (immortalPGF p s u * immortalPGF p t v) *
      stationaryPGF p (mortalPGF p s u * mortalPGF p t v) = pairFormula p (s+t) u v := by
  let r := rho p
  let y := decay p s
  let z := decay p t
  let Ds := pgfDen r y u
  let Dt := pgfDen r z v
  let Ns := pgfNum r y u
  let Nt := pgfNum r z v
  let J := (1-r*u)*(1-r*v) - r*(y*z)*(1-u)*(1-v)
  have hr : r ∈ Set.Ico (0:ℝ) 1 := ⟨(rho_range p hp).1.le,(rho_range p hp).2⟩
  have ds : 0 < Ds := pgfDen_pos r y u hr
    ⟨(decay_range p hp s hs).1.le,(decay_range p hp s hs).2⟩ hu
  have dt : 0 < Dt := pgfDen_pos r z v hr
    ⟨(decay_range p hp t ht).1.le,(decay_range p hp t ht).2⟩ hv
  have formsS := pgf_forms p hp s u hs hu
  have formsT := pgf_forms p hp t v ht hv
  let N := 1 - r*(Ns/Ds * (Nt/Dt))
  have gp := unit_mul (mortalPGF_range p hp s u hs hu) (mortalPGF_range p hp t v ht hv)
  rw [formsS.2, formsT.2] at gp
  have nPos : 0 < N := by
    change _ < 1 - r * (Ns/Ds * (Nt/Dt))
    exact sub_pos.mpr ((mul_le_of_le_one_right hr.1 gp.2).trans_lt hr.2)
  have combine : (Ds*Dt)*N = (1-r)*J := by
    calc
      _ = Ds*Dt - r*Ns*Nt := by
        dsimp only [N]
        field_simp [ds.ne',dt.ne']
      _ = _ := by dsimp only [Ds, Dt, Ns, Nt, J, pgfDen, pgfNum]; ring
  have jp : 0 < J := by
    have product : 0 < (1-r)*J := combine ▸ mul_pos (mul_pos ds dt) nPos
    exact pos_of_mul_pos_right product (sub_pos.mpr hr.2).le
  have rn : 1-r ≠ 0 := (sub_pos.mpr hr.2).ne'
  unfold stationaryPGF pairFormula
  rw [formsS.1, formsS.2, formsT.1, formsT.2, decay_add, div_mul_div_comm,div_mul_div_comm]
  change ((1-r)*(1-r)*(1-r))/((Ds*Dt)*N) = (1-r)^2/J
  rw [combine]
  field_simp [rn,jp.ne']

private theorem pair_integrated_transport {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) (M : ℝ × ℝ) (unit : M.2 ∈ Set.Icc (0:ℝ) 1) :
    (momentTransport p s M).1 * stationaryPGF p (momentTransport p s M).2 =
      M.1 * stationaryPGF p M.2 := by
  change (immortalPGF p s M.2 * M.1) * stationaryPGF p (mortalPGF p s M.2) = _
  rw [mul_comm (immortalPGF p s M.2), mul_assoc, stationary_length_transport p hp s M.2 hs unit]

private theorem route_two_same_left {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i j : Fin k)
    (il : i ∈ l.labels) (jl : j ∈ l.labels) :
    (Tree.branch sl l sr r).distance i j = l.distance i j := by
  have si := (route_present l i).2 il
  have sj := (route_present l j).2 jl
  cases hi : l.route i with
  | none => simp [hi] at si
  | some pi =>
    cases hj : l.route j with
    | none => simp [hj] at sj
    | some pj => simp [Tree.distance, Tree.route, hi, hj, pathSplitTime]

private theorem route_two_same_right {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i j : Fin k)
    (ni : i ∉ l.labels) (nj : j ∉ l.labels) (ir : i ∈ r.labels) (jr : j ∈ r.labels) :
    (Tree.branch sl l sr r).distance i j = r.distance i j := by
  have si := (route_present r i).2 ir
  have sj := (route_present r j).2 jr
  cases hi : r.route i with
  | none => simp [hi] at si
  | some pi =>
    cases hj : r.route j with
    | none => simp [hj] at sj
    | some pj =>
      simp [Tree.distance, Tree.route, hi, hj, route_no_label l i ni,
        route_no_label l j nj, pathSplitTime]

private theorem route_two_split {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i j : Fin k)
    (il : i ∈ l.labels) (jl : j ∉ l.labels) (jr : j ∈ r.labels) :
    (Tree.branch sl l sr r).distance i j =
       (sl+routeLength l i)+(sr+routeLength r j) := by
  have si := (route_present l i).2 il
  have sj := (route_present r j).2 jr
  cases hi : l.route i with
  | none => simp [hi] at si
  | some pi =>
    cases hj : r.route j with
    | none => simp [hj] at sj
    | some pj =>
      simp [Tree.distance, Tree.route, hi, hj, route_no_label l j jl, pathSplitTime, routeLength]
      ring

private theorem pathSplit_symm (xs ys : List (Bool × ℝ)) :
    pathSplitTime xs ys = pathSplitTime ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [pathSplitTime]
      by_cases same : x.1 = y.1
      · rw [ite_eq_left same, ite_eq_left same.symm]
        exact ih ys
      · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
        ring

private theorem treeDistance_symm {k : ℕ} (t : Tree k) (i j : Fin k) :
    t.distance i j = t.distance j i := pathSplit_symm _ _

private theorem pairIntegrated_formula {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock)
    (t : Tree k) (positive : t.positiveTimes) (unique : t.labels.Nodup)
    (i j : Fin k) (is : i ∈ t.labels) (js : j ∈ t.labels) (hij : i ≠ j)
    (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    integratedMoment p clock false (pairArguments i j u v) t =
      pairFormula p (clock*t.distance i j) u v := by
  let args := pairArguments i j u v
  have bounds := pairArguments_unit i j u v hu hv
  induction t with
  | leaf g =>
    have gi : i = g := by simpa [Tree.labels] using is
    have gj : j = g := by simpa [Tree.labels] using js
    exact (hij (gi.trans gj.symm)).elim
  | branch sl l sr r ihl ihr =>
    obtain ⟨slP,srP,hl,hr⟩ := positive
    change (l.labels ++ r.labels).Nodup at unique
    obtain ⟨ln,rn,disjoint⟩ := List.nodup_append.mp unique
    rw [Tree.labels, List.mem_append] at is js
    have edgeL := mul_nonneg hc slP.le
    have edgeR := mul_nonneg hc srP.le
    let ML := treeMoment p clock false args l
    let MR := treeMoment p clock false args r
    have unfoldNode : integratedMoment p clock false args (.branch sl l sr r) =
        (momentProduct (momentTransport p (clock*sl) ML) (momentTransport p (clock*sr) MR)).1 *
        stationaryPGF p (momentProduct (momentTransport p (clock*sl) ML)
          (momentTransport p (clock*sr) MR)).2 := by
      unfold integratedMoment
      rw [treeMoment_branch]
    have neutralOn (t' : Tree k) (h' : t'.positiveTimes)
        (ni : i ∉ t'.labels) (nj : j ∉ t'.labels) :
        treeMoment p clock false args t' = (1,1) :=
      treeMoment_neutral p hp clock hc args t' h' (fun l hl => by
        have li : l ≠ i := fun eq => ni (eq ▸ hl)
        have lj : l ≠ j := fun eq => nj (eq ▸ hl)
        simp [args, pairArguments, li, lj])
    have onlyI (t' : Tree k) (h' : t'.positiveTimes) (nodup : t'.labels.Nodup)
        (mem : i ∈ t'.labels) (nj : j ∉ t'.labels) :
        treeMoment p clock false args t' =
          (immortalPGF p (clock*routeLength t' i) u, mortalPGF p (clock*routeLength t' i) u) :=
      tree_single_argument p hp clock hc t' h' nodup i mem args u hu (fun l hl => by
        have lj : l ≠ j := fun eq => nj (eq ▸ hl)
        simp [args, pairArguments, lj])
    have onlyJ (t' : Tree k) (h' : t'.positiveTimes) (nodup : t'.labels.Nodup)
        (mem : j ∈ t'.labels) (ni : i ∉ t'.labels) :
        treeMoment p clock false args t' =
          (immortalPGF p (clock*routeLength t' j) v, mortalPGF p (clock*routeLength t' j) v) :=
      tree_single_argument p hp clock hc t' h' nodup j mem args v hv (fun l hl => by
        have li : l ≠ i := fun eq => ni (eq ▸ hl)
        simp [args, pairArguments, li])
    change integratedMoment p clock false args (.branch sl l sr r) = _
    rw [unfoldNode]
    rcases is with il|ir <;> rcases js with jl|jr
    · have ir0 : i ∉ r.labels := fun h => disjoint i il i h rfl
      have jr0 : j ∉ r.labels := fun h => disjoint j jl j h rfl
      have empty : MR = (1,1) := neutralOn r hr ir0 jr0
      rw [empty, momentTransport_one p hp _ edgeR, (momentProduct_one _).1]
      rw [pair_integrated_transport p hp _ edgeL ML (treeMoment_range p hp clock hc false args bounds l hl).2]
      rw [route_two_same_left sl sr l r i j il jl]
      exact ihl hl ln il jl
    · have ir0 : i ∉ r.labels := fun h => disjoint i il i h rfl
      have jl0 : j ∉ l.labels := fun h => disjoint j h j jr rfl
      have left : ML = _ := onlyI l hl ln il jl0
      have right : MR = _ := onlyJ r hr rn jr ir0
      have ilTime := mul_nonneg hc (routeLength_nonneg l hl i)
      have jrTime := mul_nonneg hc (routeLength_nonneg r hr j)
      rw [left, right, transport_along p hp _ _ _ edgeL ilTime hu,
        transport_along p hp _ _ _ edgeR jrTime hv]
      unfold momentProduct
      rw [branchPair_formula p hp _ _ _ _ (add_nonneg edgeL ilTime) (add_nonneg edgeR jrTime) hu hv,
        route_two_split sl sr l r i j il jl0 jr]
      congr 1
      ring
    · have il0 : i ∉ l.labels := fun h => disjoint i h i ir rfl
      have jr0 : j ∉ r.labels := fun h => disjoint j jl j h rfl
      have left : ML = _ := onlyJ l hl ln jl il0
      have right : MR = _ := onlyI r hr rn ir jr0
      have jlTime := mul_nonneg hc (routeLength_nonneg l hl j)
      have irTime := mul_nonneg hc (routeLength_nonneg r hr i)
      rw [left, right, transport_along p hp _ _ _ edgeL jlTime hv,
        transport_along p hp _ _ _ edgeR irTime hu]
      unfold momentProduct
      rw [branchPair_formula p hp _ _ _ _ (add_nonneg edgeL jlTime) (add_nonneg edgeR irTime) hv hu,
        pairFormula_symm _ _ v u, treeDistance_symm (.branch sl l sr r) i j,
        route_two_split sl sr l r j i jl il0 ir]
      congr 1
      ring
    · have il0 : i ∉ l.labels := fun h => disjoint i h i ir rfl
      have jl0 : j ∉ l.labels := fun h => disjoint j h j jr rfl
      have empty : ML = (1,1) := neutralOn l hl il0 jl0
      rw [empty, momentTransport_one p hp _ edgeL, (momentProduct_one _).2]
      rw [pair_integrated_transport p hp _ edgeR MR (treeMoment_range p hp clock hc false args bounds r hr).2]
      rw [route_two_same_right sl sr l r i j il0 jl0 ir jr]
      exact ihr hr rn ir jr

theorem pairLengthPGF_fromWords
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c u v : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    lengthPGF (pairMass i j (zoneMass t p c)) u v =
      (1-rho p)^2 / ((1-rho p*u)*(1-rho p*v) -
        rho p * decay p (c*t.distance i j)*(1-u)*(1-v)) := by
  rw [pairLengthPGF_boundary t p c i j u v ht hp hc.le hij hu hv]
  exact pairIntegrated_formula p hp c hc.le t ht.2.2.2 ht.2.1 i j (ht.2.2.1 i) (ht.2.2.1 j) hij u v hu hv

theorem flankBound_le_two_firstMoment {A : Type} {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℝ) :
    flankBound t p c ≤ 2 * flankFirstMomentBound t p c := by
  unfold flankBound flankFirstMomentBound
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (rho p * decay p (c * t.pendant i))]

theorem setMean_valid {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (n : ℝ) (positive : 0 < n) : (setMean p n).Valid := by
  have n1 : 0 < n+1 := by linarith
  exact ⟨div_pos positive n1, (div_lt_one n1).mpr (by linarith), hp.2.2⟩

theorem setMean_decay {A : Type} (p : Parameters A) (n s : ℝ)
    (n1 : n+1 ≠ 0) : decay (setMean p n) s = Real.exp (-(s/(n+1))) := by
  unfold decay setMean
  congr 1
  field_simp [n1]
  ring

theorem fastClock_bound_budget
    {A : Type} {k : ℕ} (t : Tree k) (p : Parameters A) (n d c e : ℝ)
    (ht : t.Valid) (hn : 0 < n) (hd : 0 < d)
    (hpendant : ∀ i, d ≤ t.pendant i) (he₀ : 0 < e) (he₁ : e < 1)
    (hc : (n+1) * Real.log (2 * (k : ℝ) / e) / d ≤ c) :
    flankBound t (setMean p n) c ≤ e := by
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast ht.1
  have k0 : 0 < (k : ℝ) := by linarith
  let q := 2 * (k : ℝ) / e
  have qpos : 0 < q := by dsimp [q]; positivity
  have q1 : 1 < q := by
    dsimp [q]
    apply (lt_div_iff₀ he₀).2
    linarith
  have qlog : 0 < Real.log q := Real.log_pos q1
  have n1 : 0 < n+1 := by linarith
  have cpos : 0 < c := (div_pos (mul_pos n1 qlog) hd).trans_le hc
  have logBudget : Real.log q ≤ (c*d)/(n+1) := by
    apply (le_div_iff₀ n1).2
    have multiplied := (div_le_iff₀ hd).mp hc
    dsimp [q]
    simpa only [mul_comm ((n : ℝ) + 1), mul_comm c d] using multiplied
  have rLe : rho (setMean p n) ≤ 1 := by
    simpa [rho, setMean] using (div_le_one n1).mpr (show n ≤ n+1 by linarith)
  have estimate (i : Fin k) : rho (setMean p n) * decay (setMean p n) (c * t.pendant i) ≤
      e / (2 * (k : ℝ)) := by
    have expBudget : Real.log q ≤ (c * t.pendant i) / (n+1) :=
      logBudget.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpendant i) cpos.le) n1.le)
    have decayBound : decay (setMean p n) (c * t.pendant i) ≤ q⁻¹ := by
      rw [setMean_decay p n _ n1.ne', ← Real.exp_log qpos, ← Real.exp_neg]
      exact Real.exp_monotone (neg_le_neg expBudget)
    have le := mul_le_mul rLe decayBound (Real.exp_nonneg _) zero_le_one
    have equation : q⁻¹ = e / (2 * (k : ℝ)) := by
      dsimp [q]
      rw [inv_div]
    simpa [equation] using le
  have scaled : flankFirstMomentBound t (setMean p n) c ≤ (k : ℝ) * (e / (2 * (k : ℝ))) := by
    unfold flankFirstMomentBound
    calc
      _ ≤ ∑ _ : Fin k, e / (2*(k:ℝ)) := Finset.sum_le_sum (fun i _ => estimate i)
      _ = _ := by simp
  have simplification : (k : ℝ) * (e / (2 * (k : ℝ))) = e/2 := by
    field_simp [k0.ne']
  rw [simplification] at scaled
  exact (flankBound_le_two_firstMoment t (setMean p n) c).trans (by linarith)

private theorem weighted_summable {X : Type} (p f : X → ℝ) (hp : Summable p)
    (bounded : ∀ x, |f x| ≤ 1) : Summable (fun x => p x * f x) :=
  Summable.of_norm_bounded hp.abs (fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bounded x))

/-- A bounded observable changes its expectation by at most total variation. -/
theorem testFunction_le_tv {X : Type} (p q f : X → ℝ)
    (hp : Summable p) (hq : Summable q) (same : (∑' x, p x) = ∑' x, q x)
    (bounded : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∑' x, p x * f x) - (∑' x, q x * f x) ≤ tv p q := by
  have unit : ∀ x, |f x| ≤ 1 := fun x => by simpa [abs_of_nonneg (bounded x).1] using (bounded x).2
  have pd := weighted_summable p f hp unit
  have qd := weighted_summable q f hq unit
  rw [← pd.tsum_sub qd]
  have centered : ∀ x, |f x - 1/2| ≤ 1 := by
    intro x
    obtain ⟨l,r⟩ := bounded x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have diff := hp.sub hq
  have score := weighted_summable (fun x => p x - q x) _ diff centered
  have zero : (∑' x, (p x - q x)) = 0 := by rw [hp.tsum_sub hq, same, sub_self]
  have centeredSum :
      (∑' x, (p x*f x-q x*f x)) = ∑' x, (p x-q x)*(f x-1/2) := by
    calc
      _ = ∑' x, ((p x-q x)*(f x-1/2) + (p x-q x)*(1/2)) := tsum_congr (fun _ => by ring)
      _ = (∑' x, (p x-q x)*(f x-1/2)) + (∑' x, (p x-q x))*(1/2) := by
        rw [score.tsum_add (diff.mul_right (1/2)), tsum_mul_right]
      _ = _ := by rw [zero, zero_mul, add_zero]
  rw [centeredSum]
  unfold tv
  have rhs : (∑' x, |p x-q x|) / 2 = ∑' x, |p x-q x| * (2:ℝ)⁻¹ := by
    rw [tsum_mul_right, div_eq_mul_inv]
  rw [rhs]
  apply score.tsum_mono (diff.abs.mul_right ((2:ℝ)⁻¹))
  intro x
  change (p x-q x)*(f x-1/2) ≤ |p x-q x| * (2:ℝ)⁻¹
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨l,r⟩ := bounded x
  norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem dependenceBound_eq_difference (r z : ℝ) (hr0 : 0 ≤ r) (hz1 : z ≤ 1) :
    dependenceBound r z = 1 / ((1+r)^2-r*z) - 1/(1+r)^2 := by
  have square : 0 < (1+r)^2 := by positivity
  have denominator : 0 < (1+r)^2-r*z := by
    have := mul_le_mul_of_nonneg_left hz1 hr0
    nlinarith [sq_nonneg r]
  unfold dependenceBound
  field_simp [square.ne', denominator.ne']
  ring


private theorem tree_distance_pos {k : ℕ} (t : Tree k) (positive : t.positiveTimes)
    (unique : t.labels.Nodup) (i j : Fin k) (is : i ∈ t.labels) (js : j ∈ t.labels)
    (distinct : i ≠ j) : 0 < t.distance i j := by
  induction t with
  | leaf h =>
    have one : i = h := by simpa [Tree.labels] using is
    have two : j = h := by simpa [Tree.labels] using js
    exact (distinct (one.trans two.symm)).elim
  | branch sl l sr r ihl ihr =>
    obtain ⟨hl,hr,lp,rp⟩ := positive
    change (l.labels ++ r.labels).Nodup at unique
    obtain ⟨ln,rn,split⟩ := List.nodup_append.mp unique
    rw [Tree.labels, List.mem_append] at is js
    rcases is with il|ir <;> rcases js with jl|jr
    · rw [route_two_same_left sl sr l r i j il jl]
      exact ihl lp ln il jl
    · have absent : j ∉ l.labels := fun h => split j h j jr rfl
      rw [route_two_split sl sr l r i j il absent jr]
      linarith [routeLength_nonneg l lp i,routeLength_nonneg r rp j]
    · have absent : i ∉ l.labels := fun h => split i h i ir rfl
      rw [treeDistance_symm (.branch sl l sr r) i j, route_two_split sl sr l r j i jl absent ir]
      linarith [routeLength_nonneg l lp j,routeLength_nonneg r rp i]
    · have ia : i ∉ l.labels := fun h => split i h i ir rfl
      have ja : j ∉ l.labels := fun h => split j h j jr rfl
      rw [route_two_same_right sl sr l r i j ia ja ir jr]
      exact ihr rp rn ir jr

private theorem pairMass_hasSum {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (i j : Fin k) (ht : t.Valid) (hp : p.Valid)
    (hc : 0 ≤ clock) :
    HasSum (pairMass i j (zoneMass t p clock)) 1 := by
  have Z := zoneMass_hasSum t p clock ht hp hc
  have carried := pushforward_expectation (fun w : LeafWords A k => (w i,w j))
    (zoneMass t p clock) (fun _ => 1) Z.summable (zoneMass_nonnegative t p clock ht hp hc)
    (fun _ => ⟨zero_le_one, le_rfl⟩)
  change HasSum (fun x : Word A × Word A => pairMass i j (zoneMass t p clock) x) 1
  simpa [pairMass, Z.tsum_eq] using carried

private theorem independent_stationary_sum {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    HasSum (productWords (stationary p) (stationary p)) 1 := by
  change HasSum (fun xy : Word A × Word A => productWords (stationary p) (stationary p) xy) 1
  simpa [productWords] using nonneg_product_hasSum (stationary p) (stationary p)
    (stationary_nonneg p hp) (stationary_nonneg p hp) 1 1
    (stationary_word_hasSum p hp) (stationary_word_hasSum p hp)

private theorem stationary_pgf_rho {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    stationaryPGF p (rho p) = 1/(1+rho p) := by
  have h := rho_range p hp
  let r := rho p
  have denom : 1-r*r = (1-r)*(1+r) := by ring
  change (1-r)/(1-r*r) = _
  rw [denom, div_mul_eq_div_div, div_self (sub_pos.mpr h.2).ne']

private theorem pair_at_rho {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (time : ℝ) (nonneg : 0 ≤ time) :
    pairFormula p time (rho p) (rho p) = 1/((1+rho p)^2-rho p*decay p time) := by
  let r := rho p
  let z := decay p time
  have h := rho_range p hp
  have rhoZ : r*z ≤ r := mul_le_of_le_one_right h.1.le (decay_range p hp time nonneg).2
  have D : 0 < (1+r)^2-r*z := by nlinarith [sq_nonneg r]
  have rhs : (1-r*r)*(1-r*r)-r*z*(1-r)*(1-r) =
      (1-r)^2*((1+r)^2-r*z) := by ring
  change (1-r)^2/((1-r*r)*(1-r*r)-r*z*(1-r)*(1-r)) = _
  rw [rhs, div_mul_eq_div_div, div_self (pow_ne_zero _ (sub_pos.mpr h.2).ne')]

theorem pairDependenceBound_fromPGF
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j) :
    dependenceBound (rho p) (decay p (c*t.distance i j)) ≤
      tv (pairMass i j (zoneMass t p c)) (productWords (stationary p) (stationary p)) := by
  let r := rho p
  let time := c*t.distance i j
  let z := decay p time
  let P := pairMass i j (zoneMass t p c)
  let Q := productWords (stationary p) (stationary p)
  let score (xy : Word A × Word A) := r^xy.1.length * r^xy.2.length
  have rBound : r ∈ Set.Icc (0:ℝ) 1 := ⟨(rho_range p hp).1.le,(rho_range p hp).2.le⟩
  have timePositive : 0 < time := mul_pos hc
    (tree_distance_pos t ht.2.2.2 ht.2.1 i j (ht.2.2.1 i) (ht.2.2.1 j) hij)
  have normalizedP : HasSum P 1 := pairMass_hasSum t p c i j ht hp hc.le
  have normalizedQ : HasSum Q 1 := independent_stationary_sum p hp
  have expectedP : (∑' xy, P xy * score xy) = 1/((1+r)^2-r*z) := by
    have eq : (∑' xy, P xy * score xy) = lengthPGF P r r := by
      unfold lengthPGF
      apply tsum_congr
      intro xy
      dsimp only [score]
      ring
    rw [eq, pairLengthPGF_fromWords t p c r r i j ht hp hc hij rBound rBound]
    exact pair_at_rho p hp time timePositive.le
  have expectedQ : (∑' xy, Q xy * score xy) = 1/(1+r)^2 := by
    let L (w : Word A) := stationary p w * r^w.length
    have s : HasSum L (stationaryPGF p r) := stationary_word_pgf p hp r rBound
    have positive (w : Word A) : 0 ≤ L w :=
      mul_nonneg (stationary_nonneg p hp w) (pow_nonneg rBound.1 _)
    have split := (nonneg_product_hasSum L L positive positive _ _ s s).tsum_eq
    have ident (xy : Word A × Word A) : Q xy * score xy = L xy.1 * L xy.2 := by
      unfold Q productWords score L
      ring
    simp_rw [ident]
    rw [split, stationary_pgf_rho p hp, div_mul_div_comm, pow_two, one_mul]
  have pointwise (xy : Word A × Word A) : 0 ≤ score xy ∧ score xy ≤ 1 :=
    unit_mul (unit_pow rBound xy.1.length) (unit_pow rBound xy.2.length)
  have final := testFunction_le_tv P Q score normalizedP.summable normalizedQ.summable
    (normalizedP.tsum_eq.trans normalizedQ.tsum_eq.symm) pointwise
  rw [expectedP, expectedQ, ← dependenceBound_eq_difference r z rBound.1
    (decay_range p hp time timePositive.le).2] at final
  exact final

private def momentEval {A : Type} (p : Parameters A) (M : ℝ × ℝ) :=
  M.1 * stationaryPGF p M.2

private theorem momentEval_PGF {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (M : ℝ × ℝ) (h : M.2 ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun x : Word A => stationary p x * (M.1*M.2^x.length)) (momentEval p M) := by
  have steady := (stationary_word_pgf p hp M.2 h).mul_left M.1
  have step (w : Word A) : M.1 * (stationary p w * M.2 ^ w.length) =
      stationary p w * (M.1 * M.2 ^ w.length) := by ring
  simpa [step, stationaryPGF, momentEval] using steady

private theorem momentEval_range {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (M : ℝ × ℝ) (h1 : M.1 ∈ Set.Icc (0:ℝ) 1) (h2 : M.2 ∈ Set.Icc (0:ℝ) 1) :
    momentEval p M ∈ Set.Icc (0:ℝ) 1 := by
  let r := rho p
  have rB := rho_range p hp
  have prod : r * M.2 ≤ r := mul_le_of_le_one_right rB.1.le h2.2
  have denom : 0 < 1 - r * M.2 := by linarith [rB.2]
  apply unit_mul h1
  exact ⟨div_nonneg (sub_nonneg.mpr rB.2.le) denom.le, (div_le_one denom).mpr (by linarith)⟩

private theorem momentEval_product_union {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (M N : ℝ × ℝ) (m1 : M.1 ∈ Set.Icc (0:ℝ) 1) (m2 : M.2 ∈ Set.Icc (0:ℝ) 1)
    (n1 : N.1 ∈ Set.Icc (0:ℝ) 1) (n2 : N.2 ∈ Set.Icc (0:ℝ) 1) :
    1 - momentEval p (momentProduct M N) ≤ (1-momentEval p M)+(1-momentEval p N) := by
  let L (w : Word A) := M.1 * M.2^w.length
  let R (w : Word A) := N.1 * N.2^w.length
  have ls := momentEval_PGF p hp M m2
  have rs := momentEval_PGF p hp N n2
  have hs := ((ls.add rs).sub (stationary_word_hasSum p hp))
  have both := momentEval_PGF p hp (momentProduct M N) (unit_mul m2 n2)
  have monotone := hs.summable.tsum_mono both.summable
    (fun w => by
      have lUnit : L w ∈ Set.Icc (0:ℝ) 1 := unit_mul m1 (unit_pow m2 _)
      have rUnit : R w ∈ Set.Icc (0:ℝ) 1 := unit_mul n1 (unit_pow n2 _)
      have inequality : L w + R w - 1 ≤ L w * R w := by
        nlinarith [mul_nonneg (sub_nonneg.mpr lUnit.2) (sub_nonneg.mpr rUnit.2)]
      have scaled := mul_le_mul_of_nonneg_left inequality (stationary_nonneg p hp w)
      change stationary p w * L w + stationary p w * R w - stationary p w ≤
        stationary p w * ((M.1*N.1)*(M.2*N.2)^w.length)
      rw [mul_pow]
      have eq : M.1*N.1*(M.2^w.length*N.2^w.length) = L w * R w := by
        unfold L R; ring
      rw [eq]
      linarith)
  rw [hs.tsum_eq,both.tsum_eq] at monotone
  linarith

private def cleanTransport {A : Type} {k : ℕ} (p : Parameters A) (t : Tree k)
    (s : ℝ) (M : ℝ × ℝ) := (immortalPGF p s M.2 * M.1, branchMortalPGF p true t s M.2)

private theorem cleanTransport_range {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (hp : p.Valid)
    (t : Tree k) (s : ℝ) (hs : 0 ≤ s) (M : ℝ × ℝ)
    (h1 : M.1 ∈ Set.Icc (0:ℝ) 1) (h2 : M.2 ∈ Set.Icc (0:ℝ) 1) :
    (cleanTransport p t s M).1 ∈ Set.Icc (0:ℝ) 1 ∧
    (cleanTransport p t s M).2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨unit_mul (immortalPGF_range p hp s M.2 hs h2) h1, branchMortalPGF_range p hp true t s M.2 hs h2⟩

private theorem treeMoment_clean_branch {A : Type} {k : ℕ} (p : Parameters A)
    (clock sl sr : ℝ) (u : Fin k → ℝ) (l r : Tree k) :
    treeMoment p clock true u (.branch sl l sr r) =
      momentProduct (cleanTransport p l (clock*sl) (treeMoment p clock true u l))
        (cleanTransport p r (clock*sr) (treeMoment p clock true u r)) := by
  simp only [treeMoment, momentProduct, cleanTransport]
  congr 1
  ring

private theorem stationary_empty_probability {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) :
    stationaryPGF p (emptyBlock p s) = 1 - rho p * decay p s := by
  let r := rho p
  let z := decay p s
  have den1 : 0 < 1-r*z := mortality_denominator_pos p hp s hs
  have den2 : 0 < 1-r*emptyBlock p s := sub_pos.mpr (beta_range p hp s hs).2
  have d : emptyBlock p s = (1-z)/(1-r*z) := rfl
  change (1-r)/(1-r*emptyBlock p s) = 1-r*z
  apply (div_eq_iff den2.ne').2
  rw [mul_comm (1-r*z), sub_mul, one_mul, d, mul_assoc, div_mul_cancel₀ _ den1.ne']
  ring

private theorem clean_transport_leaf {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) (i : Fin k) :
    1 - momentEval p (cleanTransport p (.leaf i) s (1,1)) = rho p * decay p s := by
  simp [momentEval, cleanTransport, branchMortalPGF, (pgf_ones p hp s hs).1,
    stationary_empty_probability p hp s hs]

private def seededPendant {k : ℕ} (t : Tree k) (entry : ℝ) (i : Fin k) :=
  match t with
  | .leaf _ => entry
  | .branch _ _ _ _ => t.pendant i

private theorem branch_route_nonempty {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i : Fin k)
    (seen : i ∈ (Tree.branch sl l sr r).labels) :
    ((Tree.branch sl l sr r).route i).getD [] ≠ [] := by
  rw [Tree.labels, List.mem_append] at seen
  cases fl : l.route i with
  | some path => simp [Tree.route, fl]
  | none =>
    cases fr : r.route i with
    | some path => simp [Tree.route, fl, fr]
    | none =>
      have no : ¬ i ∈ l.labels := mt (route_present l i).2 (by simp [fl])
      have noR : ¬ i ∈ r.labels := mt (route_present r i).2 (by simp [fr])
      exact False.elim (seen.elim no noR)

private theorem seeded_pendant_tail {k : ℕ} (t : Tree k) (e : ℝ) (side : Bool) (i : Fin k)
    (seen : i ∈ t.labels) :
    ((((side,e)::(t.route i).getD []).getLast?).getD (false,0)).2 = seededPendant t e i := by
  cases t with
  | leaf j =>
    have eq : i = j := by simpa [Tree.labels] using seen
    simp [Tree.route, seededPendant, eq]
  | branch sl l sr r =>
    rw [List.getLast?_cons_of_ne_nil (branch_route_nonempty sl sr l r i seen)]
    simp [seededPendant, Tree.pendant]

private theorem pendant_from_left {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i : Fin k)
    (seen : i ∈ l.labels) :
    (Tree.branch sl l sr r).pendant i = seededPendant l sl i := by
  have check := (route_present l i).2 seen
  cases pos : l.route i with
  | none => simp [pos] at check
  | some path => simpa [Tree.pendant, Tree.route, pos, List.getLast?_cons] using seeded_pendant_tail l sl false i seen

private theorem pendant_from_right {k : ℕ} (sl sr : ℝ) (l r : Tree k) (i : Fin k)
    (leftAbsent : i ∉ l.labels) (seen : i ∈ r.labels) :
    (Tree.branch sl l sr r).pendant i = seededPendant r sr i := by
  have check := (route_present r i).2 seen
  cases pos : r.route i with
  | none => simp [pos] at check
  | some path => simpa [Tree.pendant, Tree.route, pos, route_no_label l i leftAbsent, List.getLast?_cons] using
      seeded_pendant_tail r sr true i seen

private theorem clean_subtree_failure {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock)
    (t : Tree k) (ht : t.positiveTimes) (unique : t.labels.Nodup) (e : ℝ) (he : 0 ≤ e) :
    1 - momentEval p (cleanTransport p t (clock*e) (treeMoment p clock true (fun _ => 1) t))
      ≤ ∑ i ∈ t.labels.toFinset, rho p * decay p (clock * seededPendant t e i) := by
  induction t generalizing e with
  | leaf i =>
    simp [treeMoment, clean_transport_leaf p hp _ (mul_nonneg hc he) i, Tree.labels, seededPendant]
  | branch sl l sr r ihl ihr =>
    obtain ⟨sL,sR,hL,hR⟩ := ht
    change (l.labels ++ r.labels).Nodup at unique
    obtain ⟨ndL,ndR,disjoint⟩ := List.nodup_append.mp unique
    let allOne : Fin k → ℝ := fun _ => 1
    let M := treeMoment p clock true allOne (.branch sl l sr r)
    let X := cleanTransport p l (clock*sl) (treeMoment p clock true allOne l)
    let Y := cleanTransport p r (clock*sr) (treeMoment p clock true allOne r)
    have atRoot : momentEval p (cleanTransport p (.branch sl l sr r) (clock*e) M) = momentEval p M := by
      have times : (Tree.branch sl l sr r).positiveTimes := ⟨sL,sR,hL,hR⟩
      have U := (treeMoment_range p hp clock hc true allOne (fun _ => by norm_num) _ times).2
      exact pair_integrated_transport p hp _ (mul_nonneg hc he) M U
    have shape : M = momentProduct X Y := treeMoment_clean_branch p clock sl sr allOne l r
    have lx := treeMoment_range p hp clock hc true allOne (fun _ => by norm_num) l hL
    have ry := treeMoment_range p hp clock hc true allOne (fun _ => by norm_num) r hR
    have ⟨x1,x2⟩ := cleanTransport_range p hp l (clock*sl) (mul_nonneg hc sL.le) _ lx.1 lx.2
    have ⟨y1,y2⟩ := cleanTransport_range p hp r (clock*sr) (mul_nonneg hc sR.le) _ ry.1 ry.2
    have lBound := ihl hL ndL sl sL.le
    have rBound := ihr hR ndR sr sR.le
    change 1 - momentEval p X ≤ _ at lBound
    change 1 - momentEval p Y ≤ _ at rBound
    change 1 - momentEval p (cleanTransport p (.branch sl l sr r) (clock*e) M) ≤ _
    rw [atRoot, shape]
    refine (momentEval_product_union p hp X Y x1 x2 y1 y2).trans ?_
    have labelsUnion : Disjoint l.labels.toFinset r.labels.toFinset :=
      Finset.disjoint_left.mpr fun i li ri => disjoint i (List.mem_toFinset.mp li) i
        (List.mem_toFinset.mp ri) rfl
    change _ ≤ ∑ i ∈ (l.labels ++ r.labels).toFinset,
      rho p * decay p (clock * (Tree.branch sl l sr r).pendant i)
    rw [List.toFinset_append, Finset.sum_union labelsUnion]
    apply add_le_add
    · apply lBound.trans_eq
      apply Finset.sum_congr rfl
      intro i inL
      rw [pendant_from_left sl sr l r i (List.mem_toFinset.mp inL)]
    · apply rBound.trans_eq
      apply Finset.sum_congr rfl
      intro i inR
      have seen := List.mem_toFinset.mp inR
      have notL : i ∉ l.labels := fun h => disjoint i h i seen rfl
      rw [pendant_from_right sl sr l r i notL seen]

private theorem cleanZone_summary {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ clock) :
    cleanZoneProbability t p clock = momentEval p (treeMoment p clock true (fun _ => 1) t) := by
  have h := zoneWord_moment t p clock true ht hp hc (fun _ => 1) (fun _ => by norm_num)
  simpa [one_pow, Finset.prod_const_one, mul_one, cleanZoneProbability, integratedMoment, momentEval]
    using h.tsum_eq

private theorem cleanZone_range {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ clock) :
    cleanZoneProbability t p clock ∈ Set.Icc (0:ℝ) 1 := by
  rw [cleanZone_summary t p clock ht hp hc]
  have ⟨c, a⟩ := treeMoment_range p hp clock hc true (fun _ => 1) (fun _ => by norm_num) t ht.2.2.2
  exact momentEval_range p hp _ c a

private theorem cleanZone_failure {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ clock) :
    1-cleanZoneProbability t p clock ≤ flankFirstMomentBound t p clock := by
  have cover : t.labels.toFinset = Finset.univ := by ext i; simp [ht.2.2.1 i]
  rw [cleanZone_summary t p clock ht hp hc]
  cases t with
  | leaf i =>
    have n1 : k = 1 := by
      simpa [Tree.labels] using congrArg Finset.card cover.symm
    have atLeast := ht.1
    omega
  | branch sl l sr r =>
    let M := treeMoment p clock true (fun _ => 1) (.branch sl l sr r)
    have h := clean_subtree_failure p hp clock hc (.branch sl l sr r) ht.2.2.2 ht.2.1 0 le_rfl
    have U := (treeMoment_range p hp clock hc true (fun _ => 1) (fun _ => by norm_num)
      (.branch sl l sr r) ht.2.2.2).2
    have rewrite : momentEval p (cleanTransport p (.branch sl l sr r) (clock * 0) M) = momentEval p M :=
      pair_integrated_transport p hp _ (mul_nonneg hc le_rfl) M U
    change 1 - momentEval p (cleanTransport p (.branch sl l sr r) (clock*0) M) ≤ _ at h
    rw [rewrite, cover] at h
    exact h

theorem inheritedFlankProbability_unionBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    1 - cleanZoneProbability t (m.params 0) (m.clock 0) *
        cleanZoneProbability t (m.params 2) (m.clock 2) ≤
      flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2) := by
  have left := cleanZone_failure t (m.params 0) (m.clock 0) ht (hm.1 0) (hm.2 0).le
  have right := cleanZone_failure t (m.params 2) (m.clock 2) ht (hm.1 2) (hm.2 2).le
  have lRange := cleanZone_range t (m.params 0) (m.clock 0) ht (hm.1 0) (hm.2 0).le
  have rRange := cleanZone_range t (m.params 2) (m.clock 2) ht (hm.1 2) (hm.2 2).le
  linarith [mul_nonneg (sub_nonneg.mpr lRange.2) (sub_nonneg.mpr rRange.2)]

end FastFlank
