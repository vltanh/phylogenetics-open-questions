module

public import NetworkPrecision.Scores

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

variable {l s : ℕ} {Γ : Fin l → Vertex n → ℝ} {f : Fin l → Clades X → ℝ}


lemma batch_measurable (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ) :
    Measurable (jointScore N t Γ f) := by
  exact Finset.measurable_prod _ (fun i _ => ((reads_gene N t (Γ i)).measurable (f i)).comp
    (measurable_pi_apply i))

lemma batch_bounded (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (Γ : Fin l → Vertex n → ℝ) (hf : ∀ i g, 0 ≤ f i g ∧ f i g ≤ 1)
    (u : Fin l → Noise n (Fintype.card X)) : jointScore N t Γ f u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun i _ => (hf i _).1),
    prod_le_one₀ (fun i _ => (hf i _).1) (fun i _ => (hf i _).2)⟩

/-- `thm:batch` A replicate of all loci estimates the likelihood product directly. -/
theorem Proof.joint_sampling (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (l : ℕ) (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ)
    (hf : ∀ i g, 0 ≤ f i g ∧ f i g ≤ 1) (s : ℕ) (z : ℝ) (hz : 0 < z)
    (hs : 0 < s) :
    (∫ u, jointScore N t Γ f u ∂batchLaw n (Fintype.card X) l) = likelihood N t Γ f ∧
    batchRisk N t Γ f s z ≤ 2 * Real.exp (-((s:ℝ) * (2*z^2))) := by
  have eq : (∫ u, jointScore N t Γ f u ∂batchLaw n (Fintype.card X) l) = likelihood N t Γ f := by
    unfold batchLaw jointScore likelihood
    rw [integral_fintype_prod_eq_prod (fun i w => f i (gene N t (Γ i) w))]
    exact prod_congr rfl fun _ _ => expectation _ _ _ _
  have h := additive_exp (batchLaw n (Fintype.card X) l) (batch_measurable N t Γ f)
    (batch_bounded N t Γ hf) (s := s) (by positivity) hz
  rw [eq] at h
  exact ⟨eq,h⟩

lemma accumulation {z a : ℝ} (ha : 0 < a ∧ a < 1) (hz : 0 < z ∧ z < 1)
    (h : l*a ≤ z/2) : 1-z ≤ (1-a)^l ∧ (1+a)^l ≤ 1+z := by
  constructor
  · rw [sub_eq_add_neg 1 a]
    exact le_trans (by linarith [hz.1]) (one_add_mul_le_pow (a := -a) (by linarith [ha.2]) l)
  · have k : z / 2 ≤ Real.log (1+z) := by
      apply le_trans _ (Real.le_log_one_add_of_nonneg hz.1.le)
      rw [le_div_iff₀ (by linarith [hz.1])]
      nlinarith [hz.1, hz.2]
    calc
      _ ≤ Real.exp a ^ l := pow_le_pow_left₀ (by linarith [ha.1])
        (by linarith [Real.add_one_le_exp a]) _
      _ = Real.exp (l * a) := (Real.exp_natCast_mul _ _).symm
      _ ≤ 1 + z := (Real.le_log_iff_exp_le (by linarith [hz.1])).mp (h.trans k)

lemma relative_product {z a : ℝ} (ha : 0 < a ∧ a < 1) (hz : 0 < z ∧ z < 1)
    (h : l*a ≤ z/2) (p q : Fin l → ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : ∀ i, |q i - p i| ≤ p i * a) :
    |(∏ i, q i) - ∏ i, p i| ≤ (∏ i, p i) * z := by
  have ⟨lo,hi⟩ := accumulation ha hz h
  have l₀ (i) : 0 ≤ p i * (1-a) := mul_nonneg (hp i) (by linarith [ha.2])
  have l₁ (i) : p i * (1-a) ≤ q i := by linarith [(abs_le.mp (he i)).1]
  have l₂ (i) : q i ≤ p i * (1+a) := by linarith [(abs_le.mp (he i)).2]
  have l₃ := prod_le_prod₀ (s := univ) (fun i _ => l₀ i) (fun i _ => l₁ i)
  have l₄ := prod_le_prod₀ (s := univ) (fun i _ => (l₀ i).trans (l₁ i)) (fun i _ => l₂ i)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at l₃ l₄
  have b := prod_nonneg (s := univ) (fun i _ => hp i)
  rw [abs_le]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left lo b], by linarith [mul_le_mul_of_nonneg_left hi b]⟩

lemma statistic_measurable (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (f : Clades X → ℝ) (s : ℕ) :
    Measurable (statistic N t γ f s) := by
  have h (i : Fin s) := ((reads_gene N t γ).measurable f).comp
    (measurable_pi_apply (X := fun _ : Fin s => Noise n (Fintype.card X)) i)
  exact (Finset.measurable_sum _ (fun i _ => h i)).div_const _

/-- `thm:factors` Factorwise estimates need a lower bound on each mean, independent of the product. -/
theorem Proof.factor_sampling (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (l : ℕ) (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ)
    (hf : ∀ i g, 0 ≤ f i g ∧ f i g ≤ 1)
    (s : ℕ) (hs : 0 < s) (z a : ℝ) (hz : 0 < z ∧ z < 1) (ha : 0 < a ∧ a < 1)
    (h : (l:ℝ)*a ≤ z/2) (pStar : ℝ) (hp : ∀ i, pStar ≤ mean N t (Γ i) (f i)) :
    factorRisk N t Γ f s (likelihood N t Γ f * z) ≤
      (l:ℝ) * (2 * Real.exp (-((s:ℝ) * (a^2/(a+2) * pStar)))) := by
  let p := fun i => mean N t (Γ i) (f i)
  let est := fun i => statistic N t (Γ i) (f i) s
  let B := fun i => {u | |est i u - p i| > p i*a}
  let C (i : Fin l) := {u : Fin l → Fin s → Noise n (Fintype.card X) | u i ∈ B i}
  let μ := batchLaw n (Fintype.card X) s
  have k := fun i => Proof.weighted_sampling N t (Γ i) (f i) (hf i) s hs a ha
  have mm (i) : MeasurableSet (B i) :=
    by
      simp only [B, est, ← Real.norm_eq_abs]
      exact measurableSet_lt measurable_const
        ((statistic_measurable N t (Γ i) (f i) s).sub_const _).norm
  let c := 2 * Real.exp (-((s:ℝ) * (a^2/(a+2) * pStar)))
  have u (i) : (copies μ l).real (C i) ≤ c := by
    rw [show (copies μ l).real (C i) = μ.real (B i) from
      (measurePreserving_eval (fun _ : Fin l => μ) i).measureReal_preimage
        (mm i).nullMeasurableSet]
    apply (k i).2.2.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have b := ha.1
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hp i) (by positivity)) (by positivity))
  have y := (measureReal_iUnion_fintype_le (μ := copies μ l) C).trans
    (sum_le_sum (fun i _ => u i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at y
  apply le_trans _ y
  refine measureReal_mono ?_
  intro w hw
  by_contra hy
  change (∏ i, p i) * z < |(∏ i, est i (w i)) - ∏ i, p i| at hw
  apply not_le.mpr hw
  exact relative_product ha hz h p (fun i => est i (w i)) (fun i => (k i).1.1)
    (fun i => le_of_not_gt fun bad => hy (Set.mem_iUnion.mpr ⟨i,bad⟩))

end
end NetworkPrecision
