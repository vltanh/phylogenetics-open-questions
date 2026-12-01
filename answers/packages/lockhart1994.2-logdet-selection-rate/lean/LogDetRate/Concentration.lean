module
public import LogDetRate.Defs
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Convex.Jensen

@[expose] public noncomputable section
namespace LogDetRate
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Finite expectations used to expose all sampling weights. -/
def finiteMean {A : Type*} [Fintype A] (p f : A → ℝ) : ℝ := ∑ a, p a*f a

theorem finite_hoeffding {A : Type*} [Fintype A] (p f : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (hf : ∀ a, f a ∈ Set.Icc (-1:ℝ) 1)
    (ell : ℝ) : finiteMean p (fun a => Real.exp (ell*(f a-finiteMean p f))) ≤ Real.exp (ell^2/2) := by
  classical
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun a => trivial⟩
  have hsum : ∑ a, ENNReal.ofReal (p a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hp1, ENNReal.ofReal_one]
  let q := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) hsum
  have hi (g : A → ℝ) : (∫ a, g a ∂q.toMeasure) = finiteMean p g := by
    rw [PMF.integral_eq_sum]
    simp [q, finiteMean, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  have hG := hasSubgaussianMGF_of_mem_Icc (μ := q.toMeasure) (X := f)
    (a := (-1:ℝ)) (b := (1:ℝ)) (by measurability) (Filter.Eventually.of_forall hf)
  have h := hG.mgf_le ell
  norm_num at h
  simpa only [mgf, hi] using h

/-- Exact site-count vector, represented with finite support. -/
def countVector {A : Type*} {n : ℕ} (s : Fin n → A) : A →₀ ℕ :=
  ∑ i, Finsupp.single (s i) 1

/-- The multinomial law is the count pushforward of the independent ordered law.
This algebraic identity includes zero probabilities and arbitrary count events. -/
theorem multinomial_expectation {A : Type} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (n : ℕ) (f : (A → ℕ) → ℝ) :
    (∑ c ∈ Finset.piAntidiag Finset.univ n, typeMass p c*f c) =
      ∑ s : Fin n → A, (∏ i, p (s i))*f (fun a => countVector s a) := by
  classical
  let g : A → MvPolynomial A ℝ := fun a => MvPolynomial.monomial (Finsupp.single a 1) (p a)
  have hprod : (∑ a, g a)^n = ∑ s : Fin n → A,
      MvPolynomial.monomial (countVector s) (∏ i, p (s i)) := by
    calc
      _ = ∏ i : Fin n, ∑ a, g a := by simp
      _ = ∑ s : Fin n → A, ∏ i, g (s i) := Fintype.prod_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        exact (MvPolynomial.monomial_sum_prod Finset.univ (fun i => Finsupp.single (s i) 1)
          (fun i => p (s i))).symm
  have hmon (c : A → ℕ) : (Nat.multinomial Finset.univ c : MvPolynomial A ℝ)*
      (∏ a, g a^(c a)) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (typeMass p c) := by
    have hindex : (∑ a : A, (c a) • Finsupp.single a 1) = Finsupp.equivFunOnFinite.symm c := by
      ext b
      simp [Finsupp.single_apply]
    simp only [g, MvPolynomial.monomial_pow, ← MvPolynomial.monomial_sum_prod, hindex]
    change MvPolynomial.C (Nat.multinomial Finset.univ c : ℝ)*
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c) (∏ a, p a^c a) = _
    rw [MvPolynomial.C_mul_monomial]
    rfl
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset A) g n
  simp_rw [hmon] at hpow
  let L : MvPolynomial A ℝ →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ (fun c : A →₀ ℕ => f (fun a => c a))).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
  have hL (c : A →₀ ℕ) (v : ℝ) : L (MvPolynomial.monomial c v) = v*f (fun a => c a) := by
    change Finsupp.linearCombination ℝ (fun c : A →₀ ℕ => f (fun a => c a)) (Finsupp.single c v) = _
    simp
  have he := congrArg L (hpow.symm.trans hprod)
  simpa only [map_sum, hL, Finsupp.coe_equivFunOnFinite_symm] using he

/-- Uniform averages over ordered injections are random-permutation averages. -/
theorem permutation_average {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (e : U ↪ V) (f : (U ↪ V) → ℝ) :
    (∑ σ : Equiv.Perm V, f (e.trans σ.toEmbedding))/(Fintype.card (Equiv.Perm V) : ℝ) =
      (∑ v : U ↪ V, f v)/(Fintype.card (U ↪ V) : ℝ) := by
  classical
  letI : Nonempty (U ↪ V) := ⟨e⟩
  let S := fun v : U ↪ V => ∑ σ : Equiv.Perm V, f (v.trans σ.toEmbedding)
  have hconst (v : U ↪ V) : S v = S e := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair e v e.injective v.injective
    let shift : Equiv.Perm V ≃ Equiv.Perm V :=
      { toFun := fun σ => τ.trans σ
        invFun := fun σ => τ.symm.trans σ
        left_inv := by intro σ; ext x; simp
        right_inv := by intro σ; ext x; simp }
    have heq (σ : Equiv.Perm V) : v.trans σ.toEmbedding = e.trans (shift σ).toEmbedding := by
      ext i
      simpa [shift] using congrArg σ (hτ i).symm
    dsimp [S]
    simp_rw [heq]
    exact shift.sum_comp (fun σ => f (e.trans σ.toEmbedding))
  have inner (σ : Equiv.Perm V) : (∑ v : U ↪ V, f (v.trans σ.toEmbedding)) = ∑ v, f v := by
    let act : (U ↪ V) ≃ (U ↪ V) :=
      { toFun := fun v => v.trans σ.toEmbedding
        invFun := fun v => v.trans σ.symm.toEmbedding
        left_inv := by intro v; ext i; simp
        right_inv := by intro v; ext i; simp }
    exact act.sum_comp f
  have hdouble : (Fintype.card (U ↪ V) : ℝ)*S e =
      (Fintype.card (Equiv.Perm V) : ℝ)*(∑ v : U ↪ V, f v) := by
    calc
      _ = ∑ v : U ↪ V, ∑ σ : Equiv.Perm V, f (v.trans σ.toEmbedding) := by
        change (Fintype.card (U ↪ V) : ℝ)*S e = ∑ v : U ↪ V, S v
        simp_rw [hconst]
        simp
      _ = ∑ σ : Equiv.Perm V, ∑ v : U ↪ V, f (v.trans σ.toEmbedding) := Finset.sum_comm
      _ = _ := by simp_rw [inner]; simp
  apply (div_eq_div_iff (by positivity : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0)
    (by positivity : (Fintype.card (U ↪ V) : ℝ) ≠ 0)).mpr
  nlinarith [hdouble]

theorem finite_exp_jensen {I : Type*} [Fintype I] (w v : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    Real.exp (finiteMean w v) ≤ finiteMean w (fun i => Real.exp (v i)) := by
  simpa only [finiteMean, smul_eq_mul] using
    convexOn_exp.map_sum_le (fun i _ => hw i) hw1 (fun _ _ => Set.mem_univ _)

private theorem state_matrix_det_abs {k : ℕ} (x : Fin k → Fin k) :
    |(Matrix.of (fun a b => if x b=a then (1:ℝ) else 0)).det| ≤ 1 := by
  classical
  by_cases hx : Function.Injective x
  · let σ : Equiv.Perm (Fin k) := Equiv.ofBijective x ⟨hx, Finite.surjective_of_injective hx⟩
    have he : Matrix.of (fun a b => if x b=a then (1:ℝ) else 0) =
        (1 : Matrix (Fin k) (Fin k) ℝ).submatrix id σ := by
      ext a b
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      change (if x b=a then (1:ℝ) else 0) = if a=x b then 1 else 0
      simp [eq_comm]
    rw [he, Matrix.det_permute', Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h] <;> norm_num
  · unfold Function.Injective at hx
    push_neg at hx
    obtain ⟨i,j,hij,hne⟩ := hx
    rw [Matrix.det_zero_of_column_eq hne (by intro a; simp [hij])]
    norm_num

theorem signedKernel_mem_Icc {k : ℕ} (x y : Fin k → Fin k) : signedKernel x y ∈ Set.Icc (-1:ℝ) 1 := by
  have hx := state_matrix_det_abs x
  have hy := state_matrix_det_abs y
  apply abs_le.mp
  rw [signedKernel, abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem finite_chernoff_one_side {I : Type*} [Fintype I] (w X : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (b : ℝ) (hb : 0 < b)
    (hmgf : ∀ ell : ℝ, finiteMean w (fun i => Real.exp (ell*X i)) ≤ Real.exp (ell^2/(2*b)))
    (t : ℝ) (ht : 0 < t) :
    finiteMean w (fun i => if t ≤ X i then 1 else 0) ≤ Real.exp (-b*t^2/2) := by
  classical
  let ell := b*t
  have hell : 0 < ell := mul_pos hb ht
  have hmarkov : finiteMean w (fun i => if t ≤ X i then 1 else 0) ≤
      finiteMean w (fun i => Real.exp (ell*X i))/Real.exp (ell*t) := by
    unfold finiteMean
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only
    by_cases h : t ≤ X i
    · rw [if_pos h, mul_one]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hell.le)) (hw i)
    · rw [if_neg h, mul_zero]
      exact div_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (ell^2/(2*b))/Real.exp (ell*t) := hmarkov.trans
      (div_le_div_of_nonneg_right (hmgf ell) (Real.exp_pos _).le)
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [ell]
      field_simp
      <;> ring

theorem finite_chernoff_two_sided {I : Type*} [Fintype I] (w X : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (b : ℝ) (hb : 0 < b)
    (hmgf : ∀ ell : ℝ, finiteMean w (fun i => Real.exp (ell*X i)) ≤ Real.exp (ell^2/(2*b)))
    (t : ℝ) (ht : 0 < t) :
    finiteMean w (fun i => if t ≤ |X i| then 1 else 0) ≤ 2*Real.exp (-b*t^2/2) := by
  classical
  have hpos := finite_chernoff_one_side w X hw b hb hmgf t ht
  have hnegmgf (ell : ℝ) : finiteMean w (fun i => Real.exp (ell*(-X i))) ≤ Real.exp (ell^2/(2*b)) := by
    simpa only [mul_neg, neg_mul, neg_sq] using hmgf (-ell)
  have hneg := finite_chernoff_one_side w (fun i => -X i) hw b hb hnegmgf t ht
  have hsplit : finiteMean w (fun i => if t ≤ |X i| then 1 else 0) ≤
      finiteMean w (fun i => if t ≤ X i then 1 else 0)+
      finiteMean w (fun i => if t ≤ -X i then 1 else 0) := by
    unfold finiteMean
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    dsimp only
    by_cases h : t ≤ |X i|
    · rw [if_pos h]
      rcases le_total (X i) 0 with hx|hx
      · have hh : t ≤ -X i := by simpa only [abs_of_nonpos hx] using h
        rw [if_pos hh]
        split_ifs <;> norm_num
      · have hh : t ≤ X i := by simpa only [abs_of_nonneg hx] using h
        rw [if_pos hh]
        split_ifs <;> norm_num
    · rw [if_neg h]
      split_ifs <;> norm_num
  linarith

/-- Ordered iid site probability, without excluding zero-probability states. -/
def sampleWeight {A : Type*} (p : A → ℝ) {n : ℕ} (s : Fin n → A) : ℝ := ∏ i, p (s i)

theorem sampleWeight_nonneg {A : Type*} (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    {n : ℕ} (s : Fin n → A) : 0 ≤ sampleWeight p s :=
  Finset.prod_nonneg fun i _ => hp (s i)

theorem sampleWeight_sum {A : Type*} [Fintype A] (p : A → ℝ) (hp1 : ∑ a, p a = 1) (n : ℕ) :
    (∑ s : Fin n → A, sampleWeight p s) = 1 := by
  have he := Fintype.prod_sum (fun (_ : Fin n) a => p a)
  simpa only [sampleWeight, hp1, Finset.prod_const_one] using he.symm

/-- Hoeffding's independent-block MGF, before symmetrization. -/
theorem independent_blocks_mgf {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (k b : ℕ) (hb : 0 < b)
    (H : (Fin k → A) → ℝ) (hH : ∀ v, H v ∈ Set.Icc (-1:ℝ) 1) (ell : ℝ) :
    finiteMean (fun S : Fin b → (Fin k → A) => ∏ j, sampleWeight p (S j))
      (fun S => Real.exp (ell*((∑ j, H (S j))/(b:ℝ)-finiteMean (sampleWeight p) H))) ≤
        Real.exp (ell^2/(2*b)) := by
  let theta := finiteMean (sampleWeight p) H
  have hfactor (S : Fin b → (Fin k → A)) :
      Real.exp (ell*((∑ j, H (S j))/(b:ℝ)-theta)) =
        ∏ j, Real.exp ((ell/b)*(H (S j)-theta)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    <;> ring
  have hprod : finiteMean (fun S : Fin b → (Fin k → A) => ∏ j, sampleWeight p (S j))
      (fun S => Real.exp (ell*((∑ j, H (S j))/(b:ℝ)-theta))) =
      (finiteMean (sampleWeight p) (fun v => Real.exp ((ell/b)*(H v-theta))))^b := by
    unfold finiteMean
    simp_rw [hfactor, ← Finset.prod_mul_distrib]
    have he := Fintype.prod_sum (fun (_ : Fin b) v => sampleWeight p v*Real.exp ((ell/b)*(H v-theta)))
    simpa using he.symm
  rw [hprod]
  have hmgf := finite_hoeffding (sampleWeight p) H (sampleWeight_nonneg p hp) (sampleWeight_sum p hp1 k) hH (ell/b)
  calc
    _ ≤ (Real.exp ((ell/b)^2/2))^b := pow_le_pow_left₀
      (Finset.sum_nonneg fun v _ => mul_nonneg (sampleWeight_nonneg p hp v) (Real.exp_pos _).le) hmgf b
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      <;> ring

/-- Marginalizing unused sites leaves the product law of the disjoint blocks. -/
theorem fixed_blocks_mgf {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (n k b : ℕ) (hb : 0 < b)
    (e : (Fin b × Fin k) ↪ Fin n) (H : (Fin k → A) → ℝ)
    (hH : ∀ v, H v ∈ Set.Icc (-1:ℝ) 1) (ell : ℝ) :
    finiteMean (sampleWeight p) (fun s : Fin n → A =>
      Real.exp (ell*((∑ j : Fin b, H (fun i => s (e (j,i))))/b-finiteMean (sampleWeight p) H))) ≤
      Real.exp (ell^2/(2*b)) := by
  classical
  let R := {i : Fin n // i ∉ Set.range e}
  let idx : (Fin b × Fin k) ⊕ R ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl R)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let split : (Fin n → A) ≃ (Fin b → Fin k → A) × (R → A) :=
    (Equiv.arrowCongr idx (Equiv.refl A)).symm |>.trans
      (Equiv.sumArrowEquivProdArrow (Fin b × Fin k) R A) |>.trans
      (Equiv.prodCongr (Equiv.curry (Fin b) (Fin k) A) (Equiv.refl (R → A)))
  have hleft (s : Fin n → A) (j : Fin b) (i : Fin k) : (split s).1 j i = s (e (j,i)) := rfl
  have hright (s : Fin n → A) (q : R) : (split s).2 q = s q.1 := rfl
  have hweight (s : Fin n → A) : sampleWeight p s =
      (∏ j : Fin b, sampleWeight p ((split s).1 j))*(∏ q : R, p ((split s).2 q)) := by
    unfold sampleWeight
    calc
      _ = ∏ i : (Fin b × Fin k) ⊕ R, p (s (idx i)) := (idx.prod_comp (fun i => p (s i))).symm
      _ = _ := by rw [Fintype.prod_sum_type, Fintype.prod_prod_type]; rfl
  have hleft' (S : (Fin b → Fin k → A) × (R → A)) (j : Fin b) :
      (fun i => split.symm S (e (j,i))) = S.1 j := by
    funext i
    have h := hleft (split.symm S) j i
    rw [split.apply_symm_apply] at h
    exact h.symm
  have hrWeight : (∑ v : R → A, ∏ q, p (v q)) = 1 := by
    simpa only [hp1, Finset.prod_const_one] using (Fintype.prod_sum (fun (_ : R) a => p a)).symm
  have heq : finiteMean (sampleWeight p) (fun s : Fin n → A =>
      Real.exp (ell*((∑ j : Fin b, H (fun i => s (e (j,i))))/b-finiteMean (sampleWeight p) H))) =
      finiteMean (fun S : Fin b → (Fin k → A) => ∏ j, sampleWeight p (S j))
        (fun S => Real.exp (ell*((∑ j, H (S j))/b-finiteMean (sampleWeight p) H))) := by
    unfold finiteMean
    rw [← split.symm.sum_comp]
    simp_rw [hweight, split.apply_symm_apply, hleft']
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro S hS
    have he : (∑ v : R → A, (∏ j, sampleWeight p (S j))*(∏ q, p (v q))*
        Real.exp (ell*((∑ j, H (S j))/b-∑ v, sampleWeight p v*H v))) =
        ((∏ j, sampleWeight p (S j))*Real.exp (ell*((∑ j, H (S j))/b-∑ v, sampleWeight p v*H v)))*
          (∑ v : R → A, ∏ q, p (v q)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    rw [he, hrWeight, mul_one]
  exact heq.trans_le (independent_blocks_mgf p hp hp1 k b hb H hH ell)

theorem finiteMean_mono {I : Type*} [Fintype I] (w f g : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hfg : ∀ i, f i ≤ g i) : finiteMean w f ≤ finiteMean w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hw i)

theorem finiteMean_const_mul {I : Type*} [Fintype I] (w f : I → ℝ) (c : ℝ) :
    finiteMean w (fun i => c*f i) = c*finiteMean w f := by
  simp only [finiteMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem finiteMean_sub {I : Type*} [Fintype I] (w f g : I → ℝ) :
    finiteMean w (fun i => f i-g i) = finiteMean w f-finiteMean w g := by
  simp only [finiteMean, mul_sub, Finset.sum_sub_distrib]

theorem finiteMean_const {I : Type*} [Fintype I] (w : I → ℝ) (hw1 : ∑ i, w i = 1) (c : ℝ) :
    finiteMean w (fun _ => c) = c := by
  simp only [finiteMean, ← Finset.sum_mul, hw1, one_mul]

theorem finiteMean_swap {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (v : J → ℝ) (F : I → J → ℝ) :
    finiteMean w (fun i => finiteMean v (F i)) = finiteMean v (fun j => finiteMean w (fun i => F i j)) := by
  simp only [finiteMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

def blockEmbedding {n k b : ℕ} (e : (Fin b × Fin k) ↪ Fin n) (j : Fin b) : Fin k ↪ Fin n :=
  ⟨fun i => e (j,i), fun _ _ h => (Prod.mk.inj (e.injective h)).2⟩

def blockStat {A : Type*} {n k b : ℕ} (e : (Fin b × Fin k) ↪ Fin n)
    (H : (Fin k → A) → ℝ) (s : Fin n → A) : ℝ := (∑ j, H (s ∘ blockEmbedding e j))/b

def uStatistic {A : Type*} (n k : ℕ) (H : (Fin k → A) → ℝ) (s : Fin n → A) : ℝ :=
  injectiveAverage n k (fun v => H (s ∘ v))

theorem blockStat_permutation_mean {A : Type*} (n k b : ℕ) (hb : 0 < b)
    (e : (Fin b × Fin k) ↪ Fin n) (H : (Fin k → A) → ℝ) (s : Fin n → A) :
    finiteMean (fun _ : Equiv.Perm (Fin n) => 1/(Fintype.card (Equiv.Perm (Fin n)) : ℝ))
      (fun σ => blockStat e H (s ∘ σ)) = uStatistic n k H s := by
  classical
  let P : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hP : P ≠ 0 := by dsimp [P]; positivity
  have hmean (j : Fin b) : (∑ σ : Equiv.Perm (Fin n), H ((s ∘ σ) ∘ blockEmbedding e j))/P =
      uStatistic n k H s := by
    have h := permutation_average (blockEmbedding e j) (fun v => H (s ∘ v))
    simpa only [uStatistic, injectiveAverage, Fintype.card_embedding_eq, Fintype.card_fin,
      Function.comp_def, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] using h
  have hsum (j : Fin b) : (∑ σ : Equiv.Perm (Fin n), H ((s ∘ σ) ∘ blockEmbedding e j)) = P*uStatistic n k H s := by
    have h := (div_eq_iff hP).mp (hmean j)
    linarith
  unfold finiteMean blockStat
  simp only [one_div, ← Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change P⁻¹*((b:ℝ)*(P*uStatistic n k H s)/b) = _
  field_simp

/-- Random-block Jensen symmetrization preserves the independent-block MGF. -/
theorem uStatistic_mgf {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (n k b : ℕ) (hb : 0 < b)
    (e : (Fin b × Fin k) ↪ Fin n) (H : (Fin k → A) → ℝ)
    (hH : ∀ v, H v ∈ Set.Icc (-1:ℝ) 1) (ell : ℝ) :
    finiteMean (sampleWeight p) (fun s : Fin n → A =>
      Real.exp (ell*(uStatistic n k H s-finiteMean (sampleWeight p) H))) ≤
      Real.exp (ell^2/(2*b)) := by
  classical
  let w := fun _ : Equiv.Perm (Fin n) => 1/(Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hw : ∀ σ, 0 ≤ w σ := by intro σ; dsimp [w]; positivity
  have hw1 : ∑ σ, w σ = 1 := by dsimp [w]; simp
  let theta := finiteMean (sampleWeight p) H
  have hcenter (s : Fin n → A) : finiteMean w (fun σ => ell*(blockStat e H (s ∘ σ)-theta)) =
      ell*(uStatistic n k H s-theta) := by
    rw [finiteMean_const_mul, finiteMean_sub, finiteMean_const w hw1,
      blockStat_permutation_mean n k b hb e H s]
  have hj (s : Fin n → A) : Real.exp (ell*(uStatistic n k H s-theta)) ≤
      finiteMean w (fun σ => Real.exp (ell*(blockStat e H (s ∘ σ)-theta))) := by
    rw [← hcenter s]
    exact finite_exp_jensen w _ hw hw1
  calc
    _ ≤ finiteMean (sampleWeight p) (fun s : Fin n → A =>
        finiteMean w (fun σ => Real.exp (ell*(blockStat e H (s ∘ σ)-theta)))) :=
      finiteMean_mono _ _ _ (sampleWeight_nonneg p hp) hj
    _ = finiteMean w (fun σ => finiteMean (sampleWeight p) (fun s : Fin n → A =>
        Real.exp (ell*(blockStat e H (s ∘ σ)-theta)))) := finiteMean_swap _ _ _
    _ ≤ finiteMean w (fun _ => Real.exp (ell^2/(2*b))) := by
      apply finiteMean_mono _ _ _ hw
      intro σ
      exact fixed_blocks_mgf p hp hp1 n k b hb (e.trans σ.toEmbedding) H hH ell
    _ = _ := finiteMean_const w hw1 _

/-- The bounded-kernel U-statistic inequality with the exact floor(n/k) exponent. -/
theorem bounded_uStatistic_tail {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (H : (Fin k → A) → ℝ) (hH : ∀ v, H v ∈ Set.Icc (-1:ℝ) 1) (t : ℝ) (ht : 0 < t) :
    finiteMean (sampleWeight p) (fun s : Fin n → A =>
      if t ≤ |uStatistic n k H s-finiteMean (sampleWeight p) H| then 1 else 0) ≤
        2*Real.exp (-(n/k : ℕ)*t^2/2) := by
  have hb : 0 < n/k := Nat.div_pos hn hk
  let e : (Fin (n/k) × Fin k) ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n k))
  exact finite_chernoff_two_sided (sampleWeight p) _ (sampleWeight_nonneg p hp)
    (n/k : ℕ) (by exact_mod_cast hb) (fun ell => uStatistic_mgf p hp hp1 n k (n/k) hb e H hH ell) t ht

open scoped Classical in
theorem massOf_eq_ordered {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (p : A → ℝ)
    (event : (A → ℕ) → Prop) :
    massOf n p event = finiteMean (sampleWeight p) (fun s : Fin n → A =>
      if event (fun a => countVector s a) then 1 else 0) := by
  classical
  simpa only [massOf, finiteMean, sampleWeight, Finset.sum_filter, mul_ite, mul_one, mul_zero] using
    multinomial_expectation p n (fun c => if event c then 1 else 0)

theorem sum_countVector {A : Type*} [Fintype A] {n : ℕ} (s : Fin n → A) (f : A → ℝ) :
    (∑ a, (countVector s a : ℝ)*f a) = ∑ i, f (s i) := by
  classical
  unfold countVector
  simp only [Finset.sum_apply', Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finsupp.single_apply]

theorem empirical_joint_count {A : Type} [Fintype A] {n k : ℕ} (s : Fin n → A)
    (x y : A → Fin k) :
    joint x y (empirical n (fun a => countVector s a)) = sampleTable (x ∘ s) (y ∘ s) := by
  classical
  ext i j
  unfold joint empirical sampleTable
  calc
    _ = (∑ a, (countVector s a : ℝ)*(if x a=i ∧ y a=j then 1 else 0))/n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = _ := by rw [sum_countVector]; rfl

theorem finiteMean_sum {I J : Type*} [Fintype I] [Fintype J] (w : I → ℝ) (F : I → J → ℝ) :
    finiteMean w (fun i => ∑ j, F i j) = ∑ j, finiteMean w (fun i => F i j) := by
  simp only [finiteMean, Finset.mul_sum]
  rw [Finset.sum_comm]

end LogDetRate
