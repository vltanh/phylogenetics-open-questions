module

public import SequenceML.Search
public import SequenceML.Compress

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}



lemma read_parameter (a : Parameter P) (x : P → ℝ) : evaluate x a.poly = a.read x := by
  simp [Parameter.poly,Parameter.read,map_list_prod,evaluate_C,evaluate_X,Function.comp_def]

lemma list_product (a : List P) (x : P → ℝ) (h : ∀ i, x i ∈ Set.Ioc (0:ℝ) 1) :
    (a.map x).prod ∈ Set.Ioc (0:ℝ) 1 := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [List.map_cons,List.prod_cons]
    exact ⟨mul_pos (h i).1 ih.1,
      (mul_le_mul_of_nonneg_right (h i).2 ih.1.le).trans (by simpa using ih.2)⟩

/-- `lem:substitution` Rationally scaled products implement parameter sharing and positive inputs stay admissible. -/
theorem Proof.substitution {P : Type} (c : Candidate P) (x : P → ℝ) :
    (∀ p : Poly P, evaluate x (MvPolynomial.aeval (fun i => (c.parameter i).poly) p) =
      evaluate (c.inputs x) p) ∧ ((∀ i, x i ∈ Set.Ioc (0:ℝ) 1) → c.valid x) := by
  constructor
  · have j : (evaluate x).comp (MvPolynomial.aeval (fun i => (c.parameter i).poly)).toRingHom =
        evaluate (c.inputs x) := by
      apply MvPolynomial.ringHom_ext
      · intro t
        simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          MvPolynomial.aeval_C,evaluate_C]
        exact evaluate_C _ _
      intro i
      simp [Candidate.inputs,read_parameter,evaluate_X]
    exact fun _ => DFunLike.congr_fun j _
  intro h l _
  have k (i) : c.inputs x i ∈ Set.Ioc (0:ℝ) 1 := by
    have a : ((c.parameter i).scale:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by
      exact ⟨by exact_mod_cast (c.parameter i).range.1,by exact_mod_cast (c.parameter i).range.2⟩
    have b := list_product (c.parameter i).factors _ h
    exact ⟨mul_pos a.1 b.1, (mul_le_mul_of_nonneg_right a.2 b.1.le).trans (by simpa using b.2)⟩
  exact ⟨fun _ _ => k _,fun _ => ⟨(k _).1.le,(k _).2⟩⟩

/-- `thm:score` The compressed program scores a complete network and multilocus data on its admissible domain. -/
theorem Proof.program_score {P : Type} (c : Candidate P) (x : P → ℝ) (h : c.valid x) :
    c.trueScore x = evaluate x c.program := by
  rw [Candidate.trueScore,Proof.sequence_ml _ _ _ h]
  simp only [objective,Candidate.program,Proof.compress,(Proof.substitution c x).1]
  rfl

lemma power_change {l u δ : ℝ} (a : 0 ≤ l) (b : u ≤ 1) (c : l ≤ u) (e : u-l ≤ δ)
    (k : ℕ) : u^k - l^k ≤ k * δ := by
  have d := a.trans c
  induction k with
  | zero => simp
  | succ k h =>
    have x := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (pow_le_pow_left₀ a c k))
    have y := mul_le_mul_of_nonneg_right (pow_le_one₀ a (c.trans b) (n := k)) (sub_nonneg.mpr c)
    rw [pow_succ,pow_succ,Nat.cast_add_one]
    linarith

lemma prod_change (a : P →₀ ℕ) {l u : P → ℝ} {δ : ℝ}
    (h : cube l) (g : cube u) (k : l ≤ u) (e : ∀ i, u i-l i ≤ δ) (S : Finset P) :
    0 ≤ ∏ i ∈ S, l i ^ a i ∧ (∏ i ∈ S, u i ^ a i) ≤ 1 ∧
    (∏ i ∈ S, l i ^ a i) ≤ (∏ i ∈ S, u i ^ a i) ∧
    (∏ i ∈ S, u i ^ a i) - (∏ i ∈ S, l i ^ a i) ≤ (∑ i ∈ S, a i : ℕ)*δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S f ih =>
    rw [prod_insert f,prod_insert f,sum_insert f,Nat.cast_add]
    obtain ⟨x,y,z,w⟩ := ih
    have d := pow_nonneg (h i).1 (a i)
    have t := pow_le_pow_left₀ (h i).1 (k i) (a i)
    have p := pow_le_one₀ (g i).1 (g i).2 (n := a i)
    refine ⟨mul_nonneg d x,(mul_le_mul_of_nonneg_right p (x.trans z)).trans (by simpa using y),
      mul_le_mul t z x (d.trans t),?_⟩
    have u' := mul_le_mul_of_nonneg_right p (sub_nonneg.mpr z)
    have v' := mul_le_mul_of_nonneg_left (z.trans y) (sub_nonneg.mpr t)
    linarith [power_change (h i).1 (g i).2 (k i) (e i) (a i)]

lemma eval_as_sum (x : P → ℝ) (p : Poly P) :
    evaluate x p = ∑ a ∈ p.support, (p.coeff a:ℝ) * basis a x :=
  MvPolynomial.eval₂_eq _ _ _

/-- `thm:box` A polynomial box has rational upper bound on rational endpoints and shrinks at a computable rate. -/
theorem Proof.box_bound {P : Type} (p : Poly P) (l x u : P → ℝ) (δ : ℝ)
    (h : cube l) (g : cube u) (a : l ≤ x) (b : x ≤ u) (e : ∀ i, u i-l i ≤ δ) :
    evaluate x p ≤ upper p l u ∧ upper p l u ≤ evaluate u p + variation p * δ := by
  have c := a.trans b
  have v : cube x := fun i => ⟨(h i).1.trans (a i), (b i).trans (g i).2⟩
  rw [eval_as_sum,eval_as_sum,upper,variation,sum_mul,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun m _ => ?_
    split
    next t =>
      exact mul_le_mul_of_nonneg_left
        (prod_change m v g b (fun i => by linarith [a i,e i]) m.support).2.2.1
        (by exact_mod_cast t)
    next t =>
      exact mul_le_mul_of_nonpos_left
        (prod_change m h v a (fun i => by linarith [b i,e i]) m.support).2.2.1
        (by exact_mod_cast le_of_not_ge t)
  refine sum_le_sum fun m _ => ?_
  have k := (prod_change m h g c e m.support).2.2
  change basis m l ≤ basis m u ∧ basis m u - basis m l ≤ size m * δ at k
  split
  next =>
    have z : 0 ≤ (size m : ℝ) * δ := le_trans (sub_nonneg.mpr k.1) k.2
    rw [mul_assoc]; exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) z)
  next t =>
    have q : (p.coeff m:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge t
    rw [abs_of_nonpos q]
    linarith [mul_le_mul_of_nonneg_left k.2 (neg_nonneg.mpr q)]

/-- `thm:closed` The continuous extension attains a maximum on the closed cube. -/
theorem Proof.closed_maximum {P : Type} [Fintype P] (p : Poly P) :
    ∃ x, cube x ∧ ∀ y, cube y → evaluate y p ≤ evaluate x p := by
  have c : Continuous (fun y : P → ℝ => evaluate y p) := by
    simp_rw [eval_as_sum,basis]
    exact continuous_finsetSum _ (fun _ _ => continuous_const.mul
      (continuous_finsetProd _ fun _ _ => (continuous_apply _).pow _))
  have h : IsCompact {y | cube (P := P) y} := by
    rw [show {y | cube (P := P) y} = Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1) by
      ext;simp [cube,Pi.le_def,forall_and]]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨x,t,k⟩ := h.exists_isMaxOn ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩ c.continuousOn
  exact ⟨x,t,fun _ u => k u⟩

end
end SequenceML
