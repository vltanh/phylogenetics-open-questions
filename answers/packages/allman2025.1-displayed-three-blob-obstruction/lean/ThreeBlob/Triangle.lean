module

public import ThreeBlob.Defs

@[expose] public section

noncomputable section

namespace ThreeBlob

/-- `lem:graph` The degree and rank certificate gives a binary acyclic graph. -/
theorem concrete_binary_network : BinaryDAGCertificate := by
  unfold BinaryDAGCertificate
  decide +kernel

/-- `lem:graph` The triangle has the indicated boundary bridges. -/
theorem concrete_three_blob : ThreeBlobCertificate := by
  unfold ThreeBlobCertificate
  decide +kernel

/-- `lem:switch` The raw trees have exactly the selected edges. -/
theorem actual_switching_edges (z : Bool) :
    (switchingTree z).edges = switchingEdges z := by
  cases z <;> decide

/-- `lem:switch` Unary suppression gives the contracted tree in each switching. -/
theorem switching_reduction (z : Bool) : (switchingTree z).reduce = commonTree := by
  cases z <;> rfl

/-- `thm:law` Arbitrary substitutions preserve the common topology. -/
theorem grafted_switching {α : Type*} (f : Sample → ThreeBlob.Tree α) (z : Bool) :
    (switchingTree z).reduce.graft f = commonTree.graft f := by
  rw [switching_reduction]

/-- `thm:law` The full rooted topology law is a point mass. -/
theorem triangle_law_eq_atom {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) : triangleLaw g f = atomLaw (commonTree.graft f) := by
  funext u
  unfold triangleLaw
  rw [switching_reduction false, switching_reduction true]
  unfold twoMean
  ring

/-- `thm:law` A mixture over exterior states preserves the contraction identity. -/
theorem mixture_contraction {ι α : Type*} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (g : ι → ℝ) (f : ι → Sample → ThreeBlob.Tree α) :
    mixture w (fun i => triangleLaw (g i) (f i)) =
      mixture w (fun i => atomLaw (commonTree.graft (f i))) := by
  funext u
  unfold mixture
  apply Finset.sum_congr rfl
  intro i hi
  simp only [triangle_law_eq_atom]

/-- `thm:law` Any decision on equal topological laws gives equal answers. -/
theorem no_topological_detector {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) :
    ¬ ∃ detector : (ThreeBlob.Tree α → ℝ) → Bool,
      detector (atomLaw (commonTree.graft f)) = false ∧
      detector (triangleLaw g f) = true := by
  rintro ⟨detector, h₀, h₁⟩
  rw [triangle_law_eq_atom] at h₁
  rw [h₀] at h₁
  cases h₁

/-- `lem:ports` Every proper port split is a pendant split. -/
theorem three_port_cut_enumeration :
    ∀ S : Finset Port, S.Nonempty → S ≠ Finset.univ → portCut S ∈ tripodCuts := by
  decide

/-- `lem:ports` Adding any proper port cuts preserves the split set. -/
theorem three_port_cut_absorption (C : Finset PortCut) (hC : ProperLocalCuts C) :
    tripodCuts ∪ C = tripodCuts := by
  ext s
  simp only [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨S, hne, hproper, rfl⟩ := hC s h
      exact three_port_cut_enumeration S hne hproper
  · intro h
    exact Or.inl h

/-- `lem:ports` The identity holds after lifting to taxon blocks. -/
theorem lifted_three_port_absorption {β : Type*} [DecidableEq β] (lift : PortCut → β)
    (C : Finset PortCut) (hC : ProperLocalCuts C) :
    (tripodCuts ∪ C).image lift = tripodCuts.image lift := by
  rw [three_port_cut_absorption C hC]

/-- `lem:arms` The distance transform inverts pairwise arm sums. -/
theorem tripod_arm_recovery (a b c : ℝ) :
    tripodArms (a + b) (a + c) (b + c) = (a,b,c) := by
  apply Prod.ext
  · dsimp [tripodArms]
    ring
  · apply Prod.ext
    · dsimp [tripodArms]
      ring
    · dsimp [tripodArms]
      ring

/-- `thm:signal` The covariance of a two-state law factors into state differences. -/
theorem two_state_covariance (g x₀ x₁ y₀ y₁ : ℝ) :
    twoCov g x₀ x₁ y₀ y₁ = g * (1-g) * (x₁-x₀) * (y₁-y₀) := by
  unfold twoCov twoMean
  ring

/-- `thm:signal` The two nonhybrid arms have covariance minus the scaled squared length. -/
theorem metric_covariance_formula (g a b t : ℝ) :
    metricCov g a b t = -(g * (1-g) * t^2) := by
  unfold metricCov
  rw [two_state_covariance]
  ring

/-- `thm:signal` The signal is negative for positive length and interior inheritance. -/
theorem metric_covariance_negative (g a b t : ℝ) (hg₀ : 0 < g)
    (hg₁ : g < 1) (ht : 0 < t) : metricCov g a b t < 0 := by
  rw [metric_covariance_formula]
  have h : 0 < g * (1-g) * t^2 :=
    mul_pos (mul_pos hg₀ (sub_pos.mpr hg₁)) (sq_pos_of_pos ht)
  linarith

/-- `thm:signal` Vanishing requires a degenerate choice or a zero segment. -/
theorem metric_covariance_zero_iff (g a b t : ℝ) :
    metricCov g a b t = 0 ↔ g = 0 ∨ g = 1 ∨ t = 0 := by
  rw [metric_covariance_formula, neg_eq_zero]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · right
      right
      have hmul : t * t = 0 := by simpa [pow_two] using h
      rcases mul_eq_zero.mp hmul with hzero | hzero <;> exact hzero
  · rintro (h | h | h) <;> subst_vars <;> ring

@[simp] theorem mean_add {ι : Type*} [Fintype ι] (w x y : ι → ℝ) :
    mean w (fun i => x i + y i) = mean w x + mean w y := by
  unfold mean
  simp only [mul_add, Finset.sum_add_distrib]

@[simp] theorem mean_smul {ι : Type*} [Fintype ι] (w x : ι → ℝ) (c : ℝ) :
    mean w (fun i => c * x i) = c * mean w x := by
  unfold mean
  calc
    (∑ i, w i * (c * x i)) = ∑ i, c * (w i * x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = c * ∑ i, w i * x i := by rw [Finset.mul_sum]

@[simp] theorem mean_mul_const {ι : Type*} [Fintype ι] (w x : ι → ℝ) (c : ℝ) :
    mean w (fun i => x i * c) = mean w x * c := by
  unfold mean
  simp only [← mul_assoc, ← Finset.sum_mul]

theorem mean_const {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (c : ℝ) : mean w (fun _ => c) = c := by
  unfold mean
  rw [← Finset.sum_mul, hw, one_mul]

/-- `thm:signal` An independent pair of decorations contributes its own covariance. -/
theorem decorated_covariance_formula {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t = covariance w x y - g * (1-g) * t^2 := by
  unfold decoratedCov twoMean
  simp_rw [mul_add, add_mul]
  simp only [mean_add, mean_smul, mean_mul_const, mean_const w hw]
  unfold covariance
  ring

theorem sum_product_factor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    (∑ p : ι × κ, x p.1 * y p.2) = (∑ i, x i) * (∑ j, y j) := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ i, ∑ j, x i * y j) = ∑ i, x i * (∑ j, y j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = (∑ i, x i) * (∑ j, y j) := by rw [Finset.sum_mul]

theorem product_weight_normalized {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    ∑ p, productWeight w v p = 1 := by
  unfold productWeight
  rw [sum_product_factor, hw, hv, one_mul]

theorem product_mean_first {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (hv : ∑ j, v j = 1) :
    mean (productWeight w v) (fun p => x p.1) = mean w x := by
  unfold mean productWeight
  calc
    (∑ p : ι × κ, w p.1 * v p.2 * x p.1) =
        ∑ p : ι × κ, (w p.1 * x p.1) * v p.2 := by
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = (∑ i, w i * x i) * (∑ j, v j) := sum_product_factor (fun i => w i * x i) v
    _ = ∑ i, w i * x i := by rw [hv, mul_one]

theorem product_mean_second {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (y : κ → ℝ) (hw : ∑ i, w i = 1) :
    mean (productWeight w v) (fun p => y p.2) = mean v y := by
  unfold mean productWeight
  calc
    (∑ p : ι × κ, w p.1 * v p.2 * y p.2) =
        ∑ p : ι × κ, w p.1 * (v p.2 * y p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = (∑ i, w i) * (∑ j, v j * y j) := sum_product_factor w (fun j => v j * y j)
    _ = ∑ j, v j * y j := by rw [hw, one_mul]

theorem product_mean_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    mean (productWeight w v) (fun p => x p.1 * y p.2) = mean w x * mean v y := by
  unfold mean productWeight
  calc
    (∑ p : ι × κ, w p.1 * v p.2 * (x p.1 * y p.2)) =
        ∑ p : ι × κ, (w p.1 * x p.1) * (v p.2 * y p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = (∑ i, w i * x i) * (∑ j, v j * y j) := sum_product_factor (fun i => w i * x i) (fun j => v j * y j)

/-- `cor:decorations` The covariance of a finite product pair vanishes. -/
theorem independent_noise_covariance_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    covariance (productWeight w v) (fun p => x p.1) (fun p => y p.2) = 0 := by
  unfold covariance
  rw [product_mean_pair, product_mean_first w v x hv, product_mean_second w v y hw]
  ring

/-- `cor:decorations` Independent arm decorations preserve the signal. -/
theorem decorated_independent_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) (g t : ℝ) :
    decoratedCov (productWeight w v) (fun p => x p.1) (fun p => y p.2) g t =
      -(g * (1-g) * t^2) := by
  rw [decorated_covariance_formula _ _ _ (product_weight_normalized w v hw hv)]
  rw [independent_noise_covariance_zero w v x y hw hv]
  ring

/-- `cor:decorations` The exact threshold compares decoration covariance with signal strength. -/
theorem decorated_covariance_negative_iff {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t < 0 ↔ covariance w x y < g * (1-g) * t^2 := by
  rw [decorated_covariance_formula w x y hw g t]
  exact sub_neg

theorem covariancePoly_evaluation {ι σ : Type*} [Fintype ι]
    (w x y : ι → MvPolynomial σ ℝ) (a : σ → ℝ) :
    MvPolynomial.eval a (covariancePoly w x y) =
      covariance (fun i => MvPolynomial.eval a (w i))
        (fun i => MvPolynomial.eval a (x i)) (fun i => MvPolynomial.eval a (y i)) := by
  simp [covariancePoly, covariance, mean]

/-- `lem:poly` Evaluation of the switching polynomial gives the finite covariance. -/
theorem switching_covariance_polynomial {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (cA cB : (H → Bool) → E → ℝ) (g : H → ℝ) (l : E → ℝ) :
    MvPolynomial.eval (Sum.elim g l) (switchingCovariancePoly cA cB) =
      covariance (switchingWeight g) (armLength cA l) (armLength cB l) := by
  simp [switchingCovariancePoly, covariancePoly, covariance, mean,
    switchingWeightPoly, switchingWeight, armPoly, armLength, apply_ite]

/-- `lem:poly` A negative specialization witnesses a proper algebraic exception. -/
theorem polynomial_exception_proper {σ : Type*} (P : Fin 3 → MvPolynomial σ ℝ)
    (i : Fin 3) (a : σ → ℝ) (g t : ℝ) (hg₀ : 0 < g) (hg₁ : g < 1) (ht : 0 < t)
    (hw : MvPolynomial.eval a (P i) = -(g * (1-g) * t^2)) :
    P i ≠ 0 ∧ ∃ b : σ → ℝ, ¬ ∀ j : Fin 3, MvPolynomial.eval b (P j) = 0 := by
  have hp : 0 < g * (1-g) * t^2 :=
    mul_pos (mul_pos hg₀ (sub_pos.mpr hg₁)) (sq_pos_of_pos ht)
  have hn : MvPolynomial.eval a (P i) ≠ 0 := by rw [hw]; linarith
  constructor
  · intro hz
    apply hn
    simp [hz]
  · refine ⟨a, ?_⟩
    intro h
    exact hn (h i)

end ThreeBlob
