module

public import ThreeBlob.Defs

@[expose] public section

noncomputable section

namespace ThreeBlob

/-- Lemma 1: literal graph certificate for a binary six-sample DAG with a non-trivial 3-blob. -/
theorem concrete_binary_network : BinaryDAGCertificate := by
  unfold BinaryDAGCertificate
  decide +kernel

theorem concrete_three_blob : ThreeBlobCertificate := by
  unfold ThreeBlobCertificate
  decide +kernel

/-- The trees used in the proof really are the two hybrid-edge-deletion switchings. -/
theorem actual_switching_edges (z : Bool) :
    (switchingTree z).edges = switchingEdges z := by
  cases z <;> decide

/-- Lemma 2: suppressing unary vertices gives the same rooted labelled tree in both switchings. -/
theorem switching_reduction (z : Bool) : (switchingTree z).reduce = commonTree := by
  cases z <;> rfl

/-- Arbitrarily many distinct leaves can replace the six tips. -/
theorem grafted_switching {α : Type*} (f : Sample → Tree α) (z : Bool) :
    (switchingTree z).reduce.graft f = commonTree.graft f := by
  rw [switching_reduction]

/-- Theorem 3(a): the complete rooted topological DT law equals the contracted-tree law.
This equality implies equality of unrooted laws and of every quartet CF. -/
theorem triangle_law_eq_atom {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → Tree α) : triangleLaw g f = atomLaw (commonTree.graft f) := by
  funext u
  unfold triangleLaw
  rw [switching_reduction false, switching_reduction true]
  unfold twoMean
  ring

/-- Theorem 3(b): conditioning on any finite collection of exterior displayed states preserves
law equality. Neither the number of exterior states nor the grafted taxon counts is bounded. -/
theorem mixture_contraction {ι α : Type*} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (g : ι → ℝ) (f : ι → Sample → Tree α) :
    mixture w (fun i => triangleLaw (g i) (f i)) =
      mixture w (fun i => atomLaw (commonTree.graft (f i))) := by
  funext u
  unfold mixture
  apply Finset.sum_congr rfl
  intro i hi
  simp only [triangle_law_eq_atom]

/-- Corollary 4: no statistic of the exact topological distribution can separate the two models. -/
theorem no_topological_detector {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → Tree α) :
    ¬ ∃ detector : (Tree α → ℝ) → Bool,
      detector (atomLaw (commonTree.graft f)) = false ∧
      detector (triangleLaw g f) = true := by
  rintro ⟨detector, h₀, h₁⟩
  rw [triangle_law_eq_atom] at h₁
  rw [h₀] at h₁
  cases h₁

/-- Lemma 5(a): every proper cut of three ports is already a pendant cut of the tripod. -/
theorem three_port_cut_enumeration :
    ∀ S : Finset Port, S.Nonempty → S ≠ Finset.univ → portCut S ∈ tripodCuts := by
  decide

/-- Lemma 5(b): inserting any collection of local cuts cannot change the tripod split set. -/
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

/-- The cut absorption remains valid after lifting port splits to arbitrarily large taxon blocks. -/
theorem lifted_three_port_absorption {β : Type*} [DecidableEq β] (lift : PortCut → β)
    (C : Finset PortCut) (hC : ProperLocalCuts C) :
    (tripodCuts ∪ C).image lift = tripodCuts.image lift := by
  rw [three_port_cut_absorption C hC]

/-- Lemma 6: metric tripod arms are observable from its three pairwise distances. -/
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

/-- The elementary two-state covariance identity. -/
theorem two_state_covariance (g x₀ x₁ y₀ y₁ : ℝ) :
    twoCov g x₀ x₁ y₀ y₁ = g * (1-g) * (x₁-x₀) * (y₁-y₀) := by
  unfold twoCov twoMean
  ring

/-- Theorem 7(a): the non-hybrid arms of a metric triangle have strictly negative covariance. -/
theorem metric_covariance_formula (g a b t : ℝ) :
    metricCov g a b t = -(g * (1-g) * t^2) := by
  unfold metricCov
  rw [two_state_covariance]
  ring

theorem metric_covariance_negative (g a b t : ℝ) (hg₀ : 0 < g)
    (hg₁ : g < 1) (ht : 0 < t) : metricCov g a b t < 0 := by
  rw [metric_covariance_formula]
  have h : 0 < g * (1-g) * t^2 :=
    mul_pos (mul_pos hg₀ (sub_pos.mpr hg₁)) (sq_pos_of_pos ht)
  linarith

/-- The only algebraic degeneracies are a missing parent or a zero-length tree edge. -/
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

/-- Theorem 7(b): exact sensitivity to arbitrary correlated pendant noise independent of the
hybrid choice. Nonnegative normalized weights are a probability-law interpretation; the
identity only uses normalization. -/
theorem decorated_covariance_formula {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t = covariance w x y - g * (1-g) * t^2 := by
  unfold decoratedCov twoMean
  simp_rw [mul_add, add_mul]
  simp only [mean_add, mean_smul, mean_mul_const, mean_const w hw]
  unfold covariance
  ring

/-- Finite product sums factor, supplying the independence calculation used in the paper. -/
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

/-- Independence of pendant decorations is checked by a product law, not postulated as the
covariance conclusion. -/
theorem independent_noise_covariance_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    covariance (productWeight w v) (fun p => x p.1) (fun p => y p.2) = 0 := by
  unfold covariance
  rw [product_mean_pair, product_mean_first w v x hv, product_mean_second w v y hw]
  ring

/-- Theorem 8: arbitrary independent finite pendant decorations leave the triangle's signal
unchanged; finite 2-blob switching laws are a special case. -/
theorem decorated_independent_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) (g t : ℝ) :
    decoratedCov (productWeight w v) (fun p => x p.1) (fun p => y p.2) g t =
      -(g * (1-g) * t^2) := by
  rw [decorated_covariance_formula _ _ _ (product_weight_normalized w v hw hv)]
  rw [independent_noise_covariance_zero w v x y hw hv]
  ring

/-- Corollary 9: exact robustness boundary when the pendant noise is correlated. -/
theorem decorated_covariance_negative_iff {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t < 0 ↔ covariance w x y < g * (1-g) * t^2 := by
  rw [decorated_covariance_formula w x y hw g t]
  change covariance w x y - (g * (1 - g) * t^2) < 0 ↔ _
  exact sub_neg

/-- Lemma 10: every finite DT switching covariance is the evaluation of an explicit polynomial. -/
theorem covariancePoly_evaluation {ι σ : Type*} [Fintype ι]
    (w x y : ι → MvPolynomial σ ℝ) (a : σ → ℝ) :
    MvPolynomial.eval a (covariancePoly w x y) =
      covariance (fun i => MvPolynomial.eval a (w i))
        (fun i => MvPolynomial.eval a (x i)) (fun i => MvPolynomial.eval a (y i)) := by
  simp [covariancePoly, covariance, mean]

theorem switching_covariance_polynomial {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (cA cB : (H → Bool) → E → ℝ) (g : H → ℝ) (l : E → ℝ) :
    MvPolynomial.eval (Sum.elim g l) (switchingCovariancePoly cA cB) =
      covariance (switchingWeight g) (armLength cA l) (armLength cB l) := by
  simp [switchingCovariancePoly, covariancePoly, covariance, mean,
    switchingWeightPoly, switchingWeight, armPoly, armLength, apply_ite]

/-- Theorem 11: an explicit metric-triangle specialization certifies that the covariance
polynomials have a proper common zero set. Published graph reduction supplies the specialization
in the network application; no graph reduction is hidden in this finite algebraic statement. -/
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
