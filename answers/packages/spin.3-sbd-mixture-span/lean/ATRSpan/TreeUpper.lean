import ATRSpan.Pruning
import ATRSpan.TensorAssembly
import SBDSpan.Main

/-! Upper linear constraints derived from the actual finite latent-state law.
No marginal formula or path reduction is part of `GoodTreeKernels`. -/
noncomputable section
open scoped BigOperators Classical
namespace ATRSpan

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def expectation (w : κ → ℝ) (t : Shape) (M : Shape.Edge t → Kernel κ)
    (F : (Shape.Leaf t → κ) → ℝ) : ℝ := ∑ x, treeLaw w t M x * F x

def singleTest {ι : Type*} (i : ι) (a : κ) (x : ι → κ) : ℝ :=
  if x i = a then 1 else 0

def pathKernel : (t : Shape) → (Shape.Edge t → Kernel κ) → Shape.Leaf t → Kernel κ
  | .leaf, _, _ => 1
  | .fork l _, M, Sum.inl i => leftRootKernel M * pathKernel l (leftKernels M) i
  | .fork _ r, M, Sum.inr i => rightRootKernel M * pathKernel r (rightKernels M) i

theorem expectation_fork (w : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ)
    (F : (Shape.Leaf l → κ) → ℝ) (G : (Shape.Leaf r → κ) → ℝ) :
    expectation w (.fork l r) M (fun x => F (leftPattern x) * G (rightPattern x)) =
      ∑ a : κ, w a * expectation (leftRootKernel M a) l (leftKernels M) F *
        expectation (rightRootKernel M a) r (rightKernels M) G := by
  calc
    _ = ∑ u : Shape.Leaf l → κ, ∑ v : Shape.Leaf r → κ, ∑ a : κ,
        w a * treeLaw (leftRootKernel M a) l (leftKernels M) u *
          treeLaw (rightRootKernel M a) r (rightKernels M) v * (F u * G v) := by
      unfold expectation
      let e : ((l.Leaf → κ) × (r.Leaf → κ)) ≃ (Shape.Leaf (.fork l r) → κ) :=
        (Equiv.sumArrowEquivProdArrow l.Leaf r.Leaf κ).symm
      rw [← e.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [treeLaw_fork, Finset.sum_mul]
      rfl
    _ = ∑ u : Shape.Leaf l → κ, ∑ a : κ, ∑ v : Shape.Leaf r → κ,
        w a * treeLaw (leftRootKernel M a) l (leftKernels M) u *
          treeLaw (rightRootKernel M a) r (rightKernels M) v * (F u * G v) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ a : κ, ∑ u : Shape.Leaf l → κ, ∑ v : Shape.Leaf r → κ,
        w a * treeLaw (leftRootKernel M a) l (leftKernels M) u *
          treeLaw (rightRootKernel M a) r (rightKernels M) v * (F u * G v) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      unfold expectation
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem treeLaw_weight_mixture (w : κ → ℝ) (A : Kernel κ) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (x : Shape.Leaf t → κ) :
    (∑ a, w a * treeLaw (A a) t M x) =
      treeLaw (fun b => ∑ a, w a * A a b) t M x := by
  simp_rw [treeLaw_eq_message, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expectation_weight_mixture (w : κ → ℝ) (A : Kernel κ) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (F : (Shape.Leaf t → κ) → ℝ) :
    (∑ a, w a * expectation (A a) t M F) =
      expectation (fun b => ∑ a, w a * A a b) t M F := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, treeLaw_weight_mixture]

theorem expectation_one (t : Shape) :
    ∀ (w : κ → ℝ) (M : Shape.Edge t → Kernel κ),
      (∀ e, Stochastic (M e)) → expectation w t M (fun _ => 1) = ∑ a, w a := by
  induction t with
  | leaf =>
    intro w M _
    unfold expectation
    let e : κ ≃ (Shape.Leaf .leaf → κ) := (Equiv.funUnique Unit κ).symm
    have he (a : κ) : e a = (fun _ => a) := rfl
    rw [← e.sum_comp]
    simp only [he]
    simp [treeLaw_leaf]
  | fork l r hl hr =>
    intro w M hM
    have hleft (a : κ) : expectation (leftRootKernel M a) l (leftKernels M) (fun _ => 1) = 1 := by
      rw [hl _ (leftKernels M) (fun e => hM (Sum.inl (Sum.inr e)))]
      exact hM (Sum.inl (Sum.inl ())) a
    have hright (a : κ) : expectation (rightRootKernel M a) r (rightKernels M) (fun _ => 1) = 1 := by
      rw [hr _ (rightKernels M) (fun e => hM (Sum.inr (Sum.inr e)))]
      exact hM (Sum.inr (Sum.inl ())) a
    simpa only [mul_one, hleft, hright] using
      expectation_fork w l r M (fun _ => 1) (fun _ => 1)

theorem treeLaw_mass (π : κ → ℝ) (hs : ∑ a, π a = 1) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (hM : ∀ e, Stochastic (M e)) :
    SBDSpan.mass (treeLaw π t M) = 1 := by
  have h := expectation_one t π M hM
  simpa only [expectation, mul_one, SBDSpan.mass, hs] using h

theorem stationary_one (π : κ → ℝ) : Stationary π (1 : Kernel κ) := by
  intro b
  simp [Matrix.one_apply, mul_ite]

theorem stationary_product (π : κ → ℝ) (A B : Kernel κ)
    (hA : Stationary π A) (hB : Stationary π B) : Stationary π (A * B) := by
  intro b
  simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hA _]
  exact hB b

theorem reversible_one (π : κ → ℝ) : Reversible π (1 : Kernel κ) := by
  intro a b
  by_cases h : a = b
  · subst b; rfl
  · simp [Matrix.one_apply, h, Ne.symm h]

theorem reversible_product (π : κ → ℝ) (A B : Kernel κ)
    (hA : Reversible π A) (hB : Reversible π B) (hcomm : Commute A B) :
    Reversible π (A * B) := by
  intro a b
  calc
    π a * (A * B) a b = ∑ c, (π a * A a c) * B c b := by
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ c, (π c * A c a) * B c b := by simp_rw [hA a]
    _ = ∑ c, (π c * B c b) * A c a := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = ∑ c, (π b * B b c) * A c a := by simp_rw [hB _ b]
    _ = π b * (B * A) b a := by simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = π b * (A * B) b a := by rw [hcomm.eq]

theorem pathKernel_commutes (t : Shape) :
    ∀ (M : Shape.Edge t → Kernel κ) (i : Shape.Leaf t) (A : Kernel κ),
      (∀ e, Commute A (M e)) → Commute A (pathKernel t M i) := by
  induction t with
  | leaf =>
    intro M i A _
    change A * 1 = 1 * A
    simp
  | fork l r hl hr =>
    intro M i A hM
    cases i with
    | inl i =>
      exact (hM (Sum.inl (Sum.inl ()))).mul_right
        (hl (leftKernels M) i A (fun e => hM (Sum.inl (Sum.inr e))))
    | inr i =>
      exact (hM (Sum.inr (Sum.inl ()))).mul_right
        (hr (rightKernels M) i A (fun e => hM (Sum.inr (Sum.inr e))))

theorem pathKernel_stationary (π : κ → ℝ) (t : Shape) :
    ∀ (M : Shape.Edge t → Kernel κ), (∀ e, Stationary π (M e)) →
      ∀ i, Stationary π (pathKernel t M i) := by
  induction t with
  | leaf => intro M hM i; exact stationary_one π
  | fork l r hl hr =>
    intro M hM i
    cases i with
    | inl i =>
      exact stationary_product π _ _ (hM (Sum.inl (Sum.inl ())))
        (hl (leftKernels M) (fun e => hM (Sum.inl (Sum.inr e))) i)
    | inr i =>
      exact stationary_product π _ _ (hM (Sum.inr (Sum.inl ())))
        (hr (rightKernels M) (fun e => hM (Sum.inr (Sum.inr e))) i)

theorem pathKernel_reversible (π : κ → ℝ) (t : Shape) :
    ∀ (M : Shape.Edge t → Kernel κ), (∀ e, Reversible π (M e)) →
      (∀ e d, Commute (M e) (M d)) → ∀ i, Reversible π (pathKernel t M i) := by
  induction t with
  | leaf => intro M hM hc i; exact reversible_one π
  | fork l r hl hr =>
    intro M hM hc i
    cases i with
    | inl i =>
      apply reversible_product π _ _ (hM (Sum.inl (Sum.inl ())))
      · exact hl (leftKernels M) (fun e => hM (Sum.inl (Sum.inr e)))
          (fun e d => hc (Sum.inl (Sum.inr e)) (Sum.inl (Sum.inr d))) i
      · exact pathKernel_commutes l (leftKernels M) i (leftRootKernel M)
          (fun e => hc (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr e)))
    | inr i =>
      apply reversible_product π _ _ (hM (Sum.inr (Sum.inl ())))
      · exact hr (rightKernels M) (fun e => hM (Sum.inr (Sum.inr e)))
          (fun e d => hc (Sum.inr (Sum.inr e)) (Sum.inr (Sum.inr d))) i
      · exact pathKernel_commutes r (rightKernels M) i (rightRootKernel M)
          (fun e => hc (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr e)))

theorem pathKernels_commute (t : Shape) (M : Shape.Edge t → Kernel κ)
    (hc : ∀ e d, Commute (M e) (M d)) (i j : Shape.Leaf t) :
    Commute (pathKernel t M i) (pathKernel t M j) := by
  apply pathKernel_commutes t M j
  intro e
  exact (pathKernel_commutes t M i (M e) (hc e)).symm

theorem expectation_single (t : Shape) :
    ∀ (w : κ → ℝ) (M : Shape.Edge t → Kernel κ), (∀ e, Stochastic (M e)) →
      ∀ i a, expectation w t M (singleTest i a) = ∑ b, w b * pathKernel t M i b a := by
  induction t with
  | leaf =>
    intro w M hM i a
    cases i
    unfold expectation
    let e : κ ≃ (Shape.Leaf .leaf → κ) := (Equiv.funUnique Unit κ).symm
    have he (a : κ) : e a = (fun _ => a) := rfl
    rw [← e.sum_comp]
    simp only [he]
    simp [treeLaw_leaf, pathKernel, singleTest, Matrix.one_apply, mul_ite]
  | fork l r hl hr =>
    intro w M hM i a
    have hleft (b : κ) : expectation (leftRootKernel M b) l (leftKernels M) (fun _ => 1) = 1 := by
      rw [expectation_one l _ (leftKernels M) (fun e => hM (Sum.inl (Sum.inr e)))]
      exact hM (Sum.inl (Sum.inl ())) b
    have hright (b : κ) : expectation (rightRootKernel M b) r (rightKernels M) (fun _ => 1) = 1 := by
      rw [expectation_one r _ (rightKernels M) (fun e => hM (Sum.inr (Sum.inr e)))]
      exact hM (Sum.inr (Sum.inl ())) b
    cases i with
    | inl i =>
      calc
        _ = ∑ b, w b * expectation (leftRootKernel M b) l (leftKernels M) (singleTest i a) := by
          simpa only [hright, mul_one] using!
            expectation_fork w l r M (singleTest i a) (fun _ => 1)
        _ = _ := by
          simp_rw [hl _ (leftKernels M) (fun e => hM (Sum.inl (Sum.inr e)))]
          rfl
    | inr i =>
      calc
        _ = ∑ b, w b * expectation (rightRootKernel M b) r (rightKernels M) (singleTest i a) := by
          simpa only [hleft, mul_one, one_mul] using!
            expectation_fork w l r M (fun _ => 1) (singleTest i a)
        _ = _ := by
          simp_rw [hr _ (rightKernels M) (fun e => hM (Sum.inr (Sum.inr e)))]
          rfl

theorem marginal_eq_expectation (w : κ → ℝ) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (i : Shape.Leaf t) (a : κ) :
    SBDSpan.marginal (treeLaw w t M) i a = expectation w t M (singleTest i a) := by
  simp [SBDSpan.marginal, expectation, singleTest, mul_ite]

theorem treeLaw_single_marginal (π : κ → ℝ) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (hst : ∀ e, Stochastic (M e))
    (hstat : ∀ e, Stationary π (M e)) (i : Shape.Leaf t) (a : κ) :
    SBDSpan.marginal (treeLaw π t M) i a = π a := by
  rw [marginal_eq_expectation, expectation_single t π M hst]
  exact pathKernel_stationary π t M hstat i a

theorem treeLaw_common_marginals (π : κ → ℝ) (hs : ∑ a, π a = 1) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (hst : ∀ e, Stochastic (M e))
    (hstat : ∀ e, Stationary π (M e)) : SBDSpan.CommonMarginals π (treeLaw π t M) := by
  intro i a
  rw [treeLaw_single_marginal π t M hst hstat, treeLaw_mass π hs t M hst, one_mul]

theorem expectation_stationary_mixture (π : κ → ℝ) (A : Kernel κ)
    (hA : Stationary π A) (t : Shape) (M : Shape.Edge t → Kernel κ)
    (F : (Shape.Leaf t → κ) → ℝ) :
    (∑ a, π a * expectation (A a) t M F) = expectation π t M F := by
  rw [expectation_weight_mixture]
  have he : (fun b => ∑ a, π a * A a b) = π := funext hA
  rw [he]

theorem expectation_lift_left (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hst : ∀ e, Stochastic (M e))
    (hstat : Stationary π (leftRootKernel M)) (F : (Shape.Leaf l → κ) → ℝ) :
    expectation π (.fork l r) M (fun x => F (leftPattern x)) =
      expectation π l (leftKernels M) F := by
  have hright (b : κ) : expectation (rightRootKernel M b) r (rightKernels M) (fun _ => 1) = 1 := by
    rw [expectation_one r _ (rightKernels M) (fun e => hst (Sum.inr (Sum.inr e)))]
    exact hst (Sum.inr (Sum.inl ())) b
  calc
    _ = ∑ b, π b * expectation (leftRootKernel M b) l (leftKernels M) F := by
      simpa only [hright, mul_one] using! expectation_fork π l r M F (fun _ => 1)
    _ = _ := expectation_stationary_mixture π _ hstat l _ F

theorem expectation_lift_right (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hst : ∀ e, Stochastic (M e))
    (hstat : Stationary π (rightRootKernel M)) (G : (Shape.Leaf r → κ) → ℝ) :
    expectation π (.fork l r) M (fun x => G (rightPattern x)) =
      expectation π r (rightKernels M) G := by
  have hleft (b : κ) : expectation (leftRootKernel M b) l (leftKernels M) (fun _ => 1) = 1 := by
    rw [expectation_one l _ (leftKernels M) (fun e => hst (Sum.inl (Sum.inr e)))]
    exact hst (Sum.inl (Sum.inl ())) b
  calc
    _ = ∑ b, π b * expectation (rightRootKernel M b) r (rightKernels M) G := by
      simpa only [hleft, mul_one, one_mul] using! expectation_fork π l r M (fun _ => 1) G
    _ = _ := expectation_stationary_mixture π _ hstat r _ G

theorem pairMarginal_eq_expectation (w : κ → ℝ) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (i j : Shape.Leaf t) (a b : κ) :
    pairMarginal (treeLaw w t M) i j a b =
      expectation w t M (fun x => singleTest i a x * singleTest j b x) := by
  unfold pairMarginal expectation
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : x i = a <;> by_cases hj : x j = b <;> simp [singleTest, hi, hj]

theorem pairMarginal_fork_left (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hst : ∀ e, Stochastic (M e))
    (hstat : Stationary π (leftRootKernel M)) (i j : Shape.Leaf l) (a b : κ) :
    pairMarginal (treeLaw π (.fork l r) M) (Sum.inl i) (Sum.inl j) a b =
      pairMarginal (treeLaw π l (leftKernels M)) i j a b := by
  erw [pairMarginal_eq_expectation, pairMarginal_eq_expectation]
  exact expectation_lift_left π l r M hst hstat
    (fun x => singleTest i a x * singleTest j b x)

theorem pairMarginal_fork_right (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hst : ∀ e, Stochastic (M e))
    (hstat : Stationary π (rightRootKernel M)) (i j : Shape.Leaf r) (a b : κ) :
    pairMarginal (treeLaw π (.fork l r) M) (Sum.inr i) (Sum.inr j) a b =
      pairMarginal (treeLaw π r (rightKernels M)) i j a b := by
  erw [pairMarginal_eq_expectation, pairMarginal_eq_expectation]
  exact expectation_lift_right π l r M hst hstat
    (fun x => singleTest i a x * singleTest j b x)

theorem pairMarginal_fork_cross (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hst : ∀ e, Stochastic (M e))
    (i : Shape.Leaf l) (j : Shape.Leaf r) (a b : κ) :
    pairMarginal (treeLaw π (.fork l r) M) (Sum.inl i) (Sum.inr j) a b =
      ∑ c, π c * pathKernel (.fork l r) M (Sum.inl i) c a *
        pathKernel (.fork l r) M (Sum.inr j) c b := by
  erw [pairMarginal_eq_expectation]
  calc
    _ = ∑ c, π c * expectation (leftRootKernel M c) l (leftKernels M) (singleTest i a) *
        expectation (rightRootKernel M c) r (rightKernels M) (singleTest j b) :=
      expectation_fork π l r M (singleTest i a) (singleTest j b)
    _ = _ := by
      simp_rw [expectation_single l _ (leftKernels M) (fun e => hst (Sum.inl (Sum.inr e))),
        expectation_single r _ (rightKernels M) (fun e => hst (Sum.inr (Sum.inr e)))]
      rfl

theorem weighted_cross_symmetric (π : κ → ℝ) (A B : Kernel κ)
    (hA : Reversible π A) (hB : Reversible π B) (hc : Commute A B) (a b : κ) :
    (∑ c, π c * A c a * B c b) = ∑ c, π c * A c b * B c a := by
  calc
    _ = π a * (A * B) a b := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [hA c a]
      ring
    _ = π a * (B * A) a b := by rw [hc.eq]
    _ = ∑ c, (π a * B a c) * A c b := by
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ c, (π c * B c a) * A c b := by simp_rw [hB a]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      ring

theorem goodTreeKernels_left (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hM : GoodTreeKernels π (.fork l r) M) :
    GoodTreeKernels π l (leftKernels M) := by
  rcases hM with ⟨hp, hst, hstat, hrev, hc⟩
  exact ⟨fun e => hp (Sum.inl (Sum.inr e)), fun e => hst (Sum.inl (Sum.inr e)),
    fun e => hstat (Sum.inl (Sum.inr e)), fun e => hrev (Sum.inl (Sum.inr e)),
    fun e d => hc (Sum.inl (Sum.inr e)) (Sum.inl (Sum.inr d))⟩

theorem goodTreeKernels_right (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hM : GoodTreeKernels π (.fork l r) M) :
    GoodTreeKernels π r (rightKernels M) := by
  rcases hM with ⟨hp, hst, hstat, hrev, hc⟩
  exact ⟨fun e => hp (Sum.inr (Sum.inr e)), fun e => hst (Sum.inr (Sum.inr e)),
    fun e => hstat (Sum.inr (Sum.inr e)), fun e => hrev (Sum.inr (Sum.inr e)),
    fun e d => hc (Sum.inr (Sum.inr e)) (Sum.inr (Sum.inr d))⟩

theorem treeLaw_cross_pair_symmetric (π : κ → ℝ) (l r : Shape)
    (M : Shape.Edge (.fork l r) → Kernel κ) (hM : GoodTreeKernels π (.fork l r) M)
    (i : Shape.Leaf l) (j : Shape.Leaf r) (a b : κ) :
    pairMarginal (treeLaw π (.fork l r) M) (Sum.inl i) (Sum.inr j) a b =
      pairMarginal (treeLaw π (.fork l r) M) (Sum.inl i) (Sum.inr j) b a := by
  rcases hM with ⟨hp, hst, hstat, hrev, hc⟩
  rw [pairMarginal_fork_cross π l r M hst, pairMarginal_fork_cross π l r M hst]
  apply weighted_cross_symmetric
  · exact pathKernel_reversible π (.fork l r) M hrev hc (Sum.inl i)
  · exact pathKernel_reversible π (.fork l r) M hrev hc (Sum.inr j)
  · exact pathKernels_commute (.fork l r) M hc (Sum.inl i) (Sum.inr j)

theorem pairMarginal_swap_leaves {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Tensor ι κ) (i j : ι) (a b : κ) :
    pairMarginal p i j a b = pairMarginal p j i b a := by
  simp only [pairMarginal, and_comm]

theorem treeLaw_pair_symmetric (π : κ → ℝ) (t : Shape) :
    ∀ (M : Shape.Edge t → Kernel κ), GoodTreeKernels π t M → PairSymmetric (treeLaw π t M) := by
  induction t with
  | leaf =>
    intro M hM i j a b
    have hij : i = j := @Subsingleton.elim Unit _ i j
    subst j
    simp only [pairMarginal, and_comm]
  | fork l r hl hr =>
    intro M hM i j a b
    have hleft := goodTreeKernels_left π l r M hM
    have hright := goodTreeKernels_right π l r M hM
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [pairMarginal_fork_left π l r M hM.2.1 (hM.2.2.1 _),
          pairMarginal_fork_left π l r M hM.2.1 (hM.2.2.1 _)]
        exact hl (leftKernels M) hleft i j a b
      | inr j => exact treeLaw_cross_pair_symmetric π l r M hM i j a b
    | inr i =>
      cases j with
      | inl j =>
        calc
          _ = pairMarginal (treeLaw π (.fork l r) M) (Sum.inl j) (Sum.inr i) b a :=
            pairMarginal_swap_leaves _ _ _ _ _
          _ = pairMarginal (treeLaw π (.fork l r) M) (Sum.inl j) (Sum.inr i) a b :=
            treeLaw_cross_pair_symmetric π l r M hM j i b a
          _ = _ := pairMarginal_swap_leaves _ _ _ _ _
      | inr j =>
        rw [pairMarginal_fork_right π l r M hM.2.1 (hM.2.2.1 _),
          pairMarginal_fork_right π l r M hM.2.1 (hM.2.2.1 _)]
        exact hr (rightKernels M) hright i j a b

theorem treeLaw_linearConstraints (π : κ → ℝ) (hs : ∑ a, π a = 1) (t : Shape)
    (M : Shape.Edge t → Kernel κ) (hM : GoodTreeKernels π t M) :
    LinearConstraints π (treeLaw π t M) := by
  exact ⟨treeLaw_common_marginals π hs t M hM.2.1 hM.2.2.1,
    treeLaw_pair_symmetric π t M hM⟩

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

theorem mass_relabel (labels : ν ≃ ι) (p : Tensor ν κ) :
    SBDSpan.mass (fun x : ι → κ => p (x ∘ labels)) = SBDSpan.mass p := by
  exact ((Equiv.arrowCongr labels (Equiv.refl κ)).symm.sum_comp p)

theorem marginal_relabel (labels : ν ≃ ι) (p : Tensor ν κ) (i : ι) (a : κ) :
    SBDSpan.marginal (fun x : ι → κ => p (x ∘ labels)) i a =
      SBDSpan.marginal p (labels.symm i) a := by
  have h := (Equiv.arrowCongr labels (Equiv.refl κ)).symm.sum_comp
    (fun y : ν → κ => if y (labels.symm i) = a then p y else 0)
  simpa [SBDSpan.marginal, Equiv.arrowCongr_apply, Function.comp_apply] using! h

theorem pairMarginal_relabel (labels : ν ≃ ι) (p : Tensor ν κ) (i j : ι) (a b : κ) :
    pairMarginal (fun x : ι → κ => p (x ∘ labels)) i j a b =
      pairMarginal p (labels.symm i) (labels.symm j) a b := by
  have h := (Equiv.arrowCongr labels (Equiv.refl κ)).symm.sum_comp
    (fun y : ν → κ => if y (labels.symm i) = a ∧ y (labels.symm j) = b then p y else 0)
  simpa [pairMarginal, Equiv.arrowCongr_apply, Function.comp_apply] using! h

theorem linearConstraints_relabel (π : κ → ℝ) (labels : ν ≃ ι)
    (p : Tensor ν κ) (hp : LinearConstraints π p) :
    LinearConstraints π (fun x : ι → κ => p (x ∘ labels)) := by
  constructor
  · intro i a
    rw [marginal_relabel, mass_relabel]
    exact hp.1 _ _
  · intro i j a b
    rw [pairMarginal_relabel, pairMarginal_relabel]
    exact hp.2 _ _ _ _

theorem phyloSet_mass (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (p : Tensor ι κ) (hp : p ∈ phyloSet π) : SBDSpan.mass p = 1 := by
  obtain ⟨t, labels, M, hM, rfl⟩ := hp
  rw [mass_relabel]
  exact treeLaw_mass π hs t M hM.2.1

theorem phyloSet_linearConstraints (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (p : Tensor ι κ) (hp : p ∈ phyloSet π) : LinearConstraints π p := by
  obtain ⟨t, labels, M, hM, rfl⟩ := hp
  exact linearConstraints_relabel π labels _ (treeLaw_linearConstraints π hs t M hM)

theorem pairMarginal_add (p q : Tensor ι κ) (i j : ι) (a b : κ) :
    pairMarginal (p + q) i j a b = pairMarginal p i j a b + pairMarginal q i j a b := by
  unfold pairMarginal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x i = a ∧ x j = b <;> simp [h]

theorem pairMarginal_smul (c : ℝ) (p : Tensor ι κ) (i j : ι) (a b : κ) :
    pairMarginal (c • p) i j a b = c * pairMarginal p i j a b := by
  simp [pairMarginal, Finset.mul_sum, mul_ite]

def pairSubmodule : Submodule ℝ (Tensor ι κ) where
  carrier := {p | PairSymmetric p}
  zero_mem' := by intro i j a b; simp [pairMarginal]
  add_mem' := by
    intro p q hp hq i j a b
    rw [pairMarginal_add, pairMarginal_add, hp i j a b, hq i j a b]
  smul_mem' := by
    intro c p hp i j a b
    rw [pairMarginal_smul, pairMarginal_smul, hp i j a b]

def constraintSubmodule (π : κ → ℝ) : Submodule ℝ (Tensor ι κ) :=
  SBDSpan.marginalSubmodule π ⊓ pairSubmodule

theorem mem_constraintSubmodule (π : κ → ℝ) (p : Tensor ι κ) :
    p ∈ constraintSubmodule π ↔ LinearConstraints π p := Iff.rfl

theorem phyloSpan_le (π : κ → ℝ) (hs : ∑ a, π a = 1) :
    phyloSpan (ι := ι) π ≤ constraintSubmodule π := by
  apply Submodule.span_le.mpr
  intro p hp
  exact phyloSet_linearConstraints π hs p hp

end ATRSpan
