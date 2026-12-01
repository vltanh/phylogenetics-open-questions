import Ambiguity.Gap

noncomputable section
namespace Ambiguity
open scoped BigOperators Matrix Kronecker Matrix.Norms.Frobenius

lemma mixture_l1_bound {D X : Type*} [Fintype D] [Fintype X]
    (w : D → ℝ) (p q : D → X → ℝ) :
    l1dist (fun x => ∑ d, w d*p d x) (fun x => ∑ d, w d*q d x) ≤
      ∑ d, |w d| * l1dist (p d) (q d) := by
  unfold l1dist
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ x, ∑ d, |w d| * |p d x-q d x| := by
      exact Finset.sum_le_sum fun x _ => by
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun d => w d*(p d x-q d x)) Finset.univ
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

theorem correction_error_bound {D X : Type*} [Fintype D] [Fintype X] [DecidableEq X]
    (w : D → ℝ) (p q : D → X → ℝ) (K R : D → Matrix X X ℝ) (L : D → ℝ)
    (hInv : ∀ d, R d*K d=1) (hL : ∀ d x, ∑ y, |R d y x| ≤ L d) :
    l1dist (fun x => ∑ d, w d*applyKernel (R d) (q d) x)
      (fun x => ∑ d, w d*p d x) ≤
        ∑ d, |w d| * L d*l1dist (q d) (applyKernel (K d) (p d)) := by
  rw [← correct_mixture w p K R hInv]
  calc
    _ ≤ ∑ d, |w d| * l1dist (applyKernel (R d) (q d))
        (applyKernel (R d) (applyKernel (K d) (p d))) :=
      mixture_l1_bound _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro d _
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (signed_kernel_bound (R d) (q d) (applyKernel (K d) (p d)) (L d) (hL d))
        (abs_nonneg (w d))

lemma product_action {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    (M : I → Matrix α α ℝ) (p : I → α → ℝ) :
    applyKernel (productKernel M) (fun x => ∏ i, p i (x i)) =
      fun y => ∏ i, applyKernel (M i) (p i) (y i) := by
  ext y
  simp only [applyKernel, Matrix.mulVec, dotProduct, productKernel,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (x : α) => M i (y i) x * p i x)).symm

def leafMean {α : Type*} [Fintype α] [DecidableEq α] (u y : α) : ℝ :=
  1/(2*(Fintype.card α : ℝ)) + if y=u then 1/2 else 0

lemma ambiguity_uniform {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (u : α) :
    applyKernel (ambiguityMatrix u) (fun _ => 1/(Fintype.card α : ℝ)) = leafMean u := by
  have hk : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_real_pos α)
  ext y
  change (∑ x : α, (1/2 : ℝ) * ((if y = x then 1 else 0) +
    (if y = u then 1 else 0)) * (1/(Fintype.card α : ℝ))) =
      1/(2*(Fintype.card α : ℝ)) + (if y = u then 1/2 else 0)
  simp only [mul_add, add_mul, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_add_distrib]
  simp [Finset.sum_const, nsmul_eq_mul] <;> split_ifs <;> field_simp [hk] <;> ring

lemma uniform_product {α : Type*} [Fintype α] :
    (uniform : Law α) = fun x => ∏ _i : Fin 4, 1/(Fintype.card α : ℝ) := by
  ext x
  simp [uniform, one_div_pow]

lemma pair_average {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (i j : α) :
    (∑ u : α, (1/(Fintype.card α : ℝ))*leafMean u i*leafMean u j) = basePair i j := by
  have hk : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_real_pos α)
  simp only [leafMean, mul_add, add_mul, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, basePair]
  split_ifs <;> field_simp [hk] <;> ring

theorem pooled_uniform {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    pooled (uniform : Law α) = baseWitness := by
  have hk : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_real_pos α)
  have hprod (u v : α) :
      applyKernel (productKernel fun i => ambiguityMatrix (seeds u v i))
        (uniform : Law α) = fun y =>
      leafMean u (y 0)*leafMean v (y 1)*leafMean u (y 2)*leafMean v (y 3) := by
    rw [uniform_product, product_action (fun i => ambiguityMatrix (seeds u v i))
      (fun (_ : Fin 4) (_ : α) => 1/(Fintype.card α : ℝ))]
    simp_rw [ambiguity_uniform]
    ext y
    simp [Fin.prod_univ_succ,seeds]
    ring
  ext y
  unfold pooled
  simp_rw [hprod]
  calc
    _ = ∑ u, ∑ v,
        ((1/(Fintype.card α : ℝ))*leafMean u (y 0)*leafMean u (y 2)) *
        ((1/(Fintype.card α : ℝ))*leafMean v (y 1)*leafMean v (y 3)) := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      field_simp [hk] <;> ring
    _ = (∑ u, (1/(Fintype.card α : ℝ))*leafMean u (y 0)*leafMean u (y 2)) *
        (∑ v, (1/(Fintype.card α : ℝ))*leafMean v (y 1)*leafMean v (y 3)) := by
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
    _ = _ := by rw [pair_average,pair_average]; rfl

theorem pooled_contraction {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p q : Law α) : l1dist (pooled p) (pooled q) ≤ l1dist p q := by
  have hk : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_real_pos α)
  have h := mixture_l1_bound
    (fun _uv : α×α => 1/(Fintype.card α : ℝ)^2)
    (fun uv => applyKernel (productKernel fun i => ambiguityMatrix (seeds uv.1 uv.2 i)) p)
    (fun uv => applyKernel (productKernel fun i => ambiguityMatrix (seeds uv.1 uv.2 i)) q)
  simp only [Fintype.sum_prod_type] at h
  change l1dist (pooled p) (pooled q) ≤ _ at h
  apply le_trans h
  calc
    _ ≤ ∑ _u : α, ∑ _v : α, (1/(Fintype.card α : ℝ)^2)*l1dist p q := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(Fintype.card α : ℝ)^2)]
      exact mul_le_mul_of_nonneg_left
        (stochastic_contraction (product_stochastic _ fun i => ambiguity_stochastic _) p q)
        (by positivity)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul] <;> field_simp [hk] <;> ring

lemma uniform_probability (α : Type*) [Fintype α] [Nonempty α] :
    Probability (uniform : Law α) := by
  constructor
  · intro x; dsimp [uniform]; positivity
  · have hk : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_real_pos α)
    simp [uniform,Pattern,Fintype.card_fun,Finset.sum_const,nsmul_eq_mul] <;> field_simp [hk]

lemma jc_stochastic {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {a : ℝ} (ha0 : 0≤a) (ha1 : a≤1) : Stochastic (jc a : Matrix α α ℝ) := by
  have hk : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_real_pos α)
  constructor
  · intro y x
    unfold jc
    exact add_nonneg (by split_ifs <;> positivity)
      (div_nonneg (sub_nonneg.mpr ha1) (le_of_lt (card_real_pos α)))
  · intro x
    simp [jc,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] <;> field_simp [hk] <;> ring

lemma minorization_l1 {X : Type*} [Fintype X]
    (p q : X → ℝ) (hp : Probability p) (hq : Probability q)
    (c : ℝ) (hc0 : 0≤c) (hc1 : c≤1) (hminor : ∀ x, c*q x ≤ p x) :
    l1dist p q ≤ 2*(1-c) := by
  unfold l1dist
  calc
    _ ≤ ∑ x, (p x+q x-2*c*q x) := by
      apply Finset.sum_le_sum; intro x _
      apply abs_le.mpr
      have hqle : c*q x ≤ q x := by
        simpa using mul_le_mul_of_nonneg_right hc1 (hq.1 x)
      constructor <;> linarith [hminor x]
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      rw [hp.2,hq.2]; ring

/-- Any latent law, passed through four finite JC pendant channels, is near uniform. -/
theorem terminal_uniform_bound {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : Law α) (hp : Probability p) {a : ℝ} (ha0 : 0≤a) (ha1 : a≤1) :
    Probability (terminal a p) ∧ l1dist (terminal a p) uniform ≤ 8*a := by
  have hk := card_real_pos α
  have hchannel := product_stochastic (fun _ : Fin 4 => (jc a : Matrix α α ℝ))
    (fun _ => jc_stochastic ha0 ha1)
  have ht : Probability (terminal a p) := applyKernel_probability hchannel hp
  refine ⟨ht,?_⟩
  have hminor : ∀ y : Pattern α, (1-a)^4*(uniform y) ≤ terminal a p y := by
    intro y
    have hentry (x : Pattern α) :
        ((1-a)/(Fintype.card α : ℝ))^4 ≤ productKernel (fun _ : Fin 4 => jc a) y x := by
      have hc : ∀ i : Fin 4, (1-a)/(Fintype.card α : ℝ) ≤ jc a (y i) (x i) := by
        intro i; unfold jc; split_ifs <;> linarith
      have hh := Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => (by positivity : (0:ℝ) ≤ (1-a)/(Fintype.card α : ℝ)))
        (fun i _ => hc i)
      simpa only [productKernel, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
    calc
      (1-a)^4*uniform y = ((1-a)/(Fintype.card α : ℝ))^4 * ∑ x, p x := by
        rw [hp.2]; simp [uniform, div_pow, div_eq_mul_inv, mul_pow]
      _ = ∑ x, ((1-a)/(Fintype.card α : ℝ))^4*p x := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (hentry x) (hp.1 x)
  have hc0 : (0:ℝ) ≤ (1-a)^4 := by positivity
  have hc1 : (1-a)^4 ≤ 1 := by
    exact pow_le_one₀ (by linarith) (by linarith)
  have hb := minorization_l1 (terminal a p) uniform ht (uniform_probability α)
    ((1-a)^4) hc0 hc1 hminor
  apply le_trans hb
  have hpoly : 0 ≤ a^2*((a-2)^2+2) := mul_nonneg (sq_nonneg a) (by positivity)
  nlinarith

theorem pooled_misranking {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : Law α) (r : ℕ) (hr1 : 1≤r) (hr2 : r<(Fintype.card α)^2)
    (hclose : l1dist p uniform < 1/(2*inverseBound α)) :
    rankScore r (flat (pairing1 α) (pooled p)) <
      rankScore r (flat (pairing0 α) (pooled p)) ∧
    rankScore r (flat (pairing1 α) (pooled p)) <
      rankScore r (flat (pairing2 α) (pooled p)) := by
  apply strict_score_comparison (pooled p) r hr1 hr2
  rw [← pooled_uniform]
  exact lt_of_le_of_lt (pooled_contraction p uniform) hclose

/-- Explicit positive terminal parameters force the wrong quartet for any latent law. -/
theorem terminal_misranking {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : Law α) (hp : Probability p) (r : ℕ) (hr1 : 1≤r)
    (hr2 : r<(Fintype.card α)^2) {a : ℝ} (ha0 : 0<a) (ha1 : a≤1)
    (ha : 16*inverseBound α*a < 1) :
    rankScore r (flat (pairing1 α) (pooled (terminal a p))) <
      rankScore r (flat (pairing0 α) (pooled (terminal a p))) ∧
    rankScore r (flat (pairing1 α) (pooled (terminal a p))) <
      rankScore r (flat (pairing2 α) (pooled (terminal a p))) := by
  apply pooled_misranking (terminal a p) r hr1 hr2
  apply lt_of_le_of_lt (terminal_uniform_bound p hp (le_of_lt ha0) ha1).2
  apply (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (bound_pos α))).2
  nlinarith

lemma coalescent_rank_admissible (k : ℕ) (hk : 2 ≤ k) :
    1 ≤ k*(k+1)/2 ∧ k*(k+1)/2 < k^2 := by
  have hp : 2 ≤ k*(k+1) := by nlinarith
  have hkk : k < k*k := by
    simpa using mul_lt_mul_of_pos_left (show 1<k by omega) (show 0<k by omega)
  constructor
  · omega
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2
    nlinarith

end Ambiguity
