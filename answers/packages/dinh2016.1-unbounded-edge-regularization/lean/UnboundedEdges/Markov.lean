import UnboundedEdges.Concentration

noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace UnboundedEdges

variable {S E A : Type*} [Fintype S]

lemma stochastic_entry (P : E → S → S → ℝ) (hP : Stochastic P) (e : E) (s v : S) :
    0 ≤ P e s v ∧ P e s v ≤ 1 := by
  classical
  refine ⟨hP.1 _ _ _, ?_⟩
  calc P e s v ≤ ∑ w, P e s w := Finset.single_le_sum (fun w _ => hP.1 _ _ _) (Finset.mem_univ v)
       _ = 1 := hP.2 e s

lemma kernel_bounds (P : E → S → S → ℝ) (hP : Stochastic P)
    (e : E) (s : S) {f : S → ℝ} {a b : ℝ} (hf : ∀ v, a ≤ f v ∧ f v ≤ b) :
    a ≤ (∑ v, P e s v * f v) ∧ (∑ v, P e s v * f v) ≤ b := by
  have hc (c : ℝ) : (∑ v, P e s v * c) = c := by rw [← Finset.sum_mul, hP.2]; ring
  constructor
  · calc a = ∑ v, P e s v * a := (hc a).symm
         _ ≤ ∑ v, P e s v * f v := Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hf v).1 (hP.1 _ _ _))
  · calc (∑ v, P e s v * f v) ≤ ∑ v, P e s v * b := Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hf v).2 (hP.1 _ _ _))
         _ = b := hc b

theorem matrix_unit (P : E → S → S → ℝ) (hP : Stochastic P)
    (y : A → S) (t : Tree E A) (s : S) :
    0 ≤ matrixPrune P y t s ∧ matrixPrune P y t s ≤ 1 := by
  induction t generalizing s with
  | leaf e a => exact stochastic_entry P hP e s (y a)
  | fork e l r ihl ihr =>
      apply kernel_bounds P hP
      intro v
      exact ⟨mul_nonneg (ihl v).1 (ihr v).1,
        (mul_le_mul (ihl v).2 (ihr v).2 (ihr v).1 (by norm_num)).trans_eq (one_mul 1)⟩

theorem matrix_floor (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 ≤ c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) (s : S) :
    c ^ t.leaves ≤ matrixPrune P y t s := by
  induction t generalizing s with
  | leaf e a => simpa [matrixPrune, Tree.leaves] using hf s (y a)
  | fork e l r ihl ihr =>
      have hlo (v : S) : c ^ (l.leaves + r.leaves) ≤ matrixPrune P y l v * matrixPrune P y r v := by
        rw [pow_add]
        exact mul_le_mul (ihl hf.1 v) (ihr hf.2 v) (pow_nonneg hc _) (matrix_unit P hP y l v).1
      -- The lower half of the weighted-sum estimate does not need an upper bound.
      calc c ^ (Tree.leaves (.fork e l r)) = ∑ v, P e s v * c ^ (l.leaves + r.leaves) := by
             rw [← Finset.sum_mul, hP.2]; simp [Tree.leaves]
           _ ≤ ∑ v, P e s v * (matrixPrune P y l v * matrixPrune P y r v) :=
             Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hlo v) (hP.1 _ _ _))
           _ = matrixPrune P y (.fork e l r) s := rfl

theorem matrix_bounds (π : Stationary S) (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 ≤ c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) :
    c ^ t.leaves ≤ matrixProb π t P y ∧ matrixProb π t P y ≤ 1 := by
  classical
  exact average_bounds π (fun s => ⟨matrix_floor P hP hc y t hf s, (matrix_unit P hP y t s).2⟩)

lemma kernel_abs (P Q : E → S → S → ℝ) (hQ : Stochastic Q)
    (e : E) (s : S) {f g : S → ℝ} {δ b : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (hPQ : ∀ v, |P e s v - Q e s v| ≤ δ) (hfg : ∀ v, |f v - g v| ≤ b) :
    |(∑ v, P e s v * f v) - ∑ v, Q e s v * g v| ≤ Fintype.card S * δ + b := by
  have hfirst : |∑ v, (P e s v - Q e s v) * f v| ≤ Fintype.card S * δ := by
    calc |∑ v, (P e s v - Q e s v) * f v| ≤ ∑ v, |(P e s v - Q e s v) * f v| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ : S, δ := Finset.sum_le_sum (fun v _ => by
           rw [abs_mul, abs_of_nonneg (hf v).1]
           exact (mul_le_mul (hPQ v) (hf v).2 (hf v).1 hδ).trans_eq (mul_one δ))
         _ = Fintype.card S * δ := by simp
  have hsecond : |∑ v, Q e s v * (f v - g v)| ≤ b := by
    calc |∑ v, Q e s v * (f v - g v)| ≤ ∑ v, |Q e s v * (f v - g v)| := Finset.abs_sum_le_sum_abs _ _
         _ = ∑ v, Q e s v * |f v - g v| := by
           apply Finset.sum_congr rfl; intro v _; rw [abs_mul, abs_of_nonneg (hQ.1 _ _ _)]
         _ ≤ ∑ v, Q e s v * b := Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hfg v) (hQ.1 _ _ _))
         _ = b := by rw [← Finset.sum_mul, hQ.2]; ring
  calc |(∑ v, P e s v * f v) - ∑ v, Q e s v * g v| =
      |(∑ v, (P e s v - Q e s v) * f v) + ∑ v, Q e s v * (f v - g v)| := by
        congr 1; simp [sub_mul, mul_sub, Finset.sum_sub_distrib]
       _ ≤ |∑ v, (P e s v - Q e s v) * f v| + |∑ v, Q e s v * (f v - g v)| := abs_add_le _ _
       _ ≤ Fintype.card S * δ + b := add_le_add hfirst hsecond

theorem matrix_lipschitz [Nonempty S] (π : Stationary S)
    (P Q : E → S → S → ℝ) (hP : Stochastic P) (hQ : Stochastic Q)
    {δ : ℝ} (hδ : 0 ≤ δ) (hPQ : ∀ e s v, |P e s v - Q e s v| ≤ δ)
    (y : A → S) (t : Tree E A) :
    |matrixProb π t P y - matrixProb π t Q y| ≤ Fintype.card S * t.edges * δ := by
  classical
  apply average_abs π
  intro s
  have hs : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (inferInstance : Nonempty S)))
  induction t generalizing s with
  | leaf e a =>
      have h := hPQ e s (y a)
      simpa [matrixPrune, Tree.edges] using h.trans (by nlinarith)
  | fork e l r ihl ihr =>
      have hfg (v : S) : |matrixPrune P y l v * matrixPrune P y r v - matrixPrune Q y l v * matrixPrune Q y r v| ≤
          (Fintype.card S : ℝ) * l.edges * δ + Fintype.card S * r.edges * δ :=
        (product_abs (matrix_unit P hP y r v) (matrix_unit Q hQ y l v)).trans (add_le_add (ihl v) (ihr v))
      have hf (v : S) : 0 ≤ matrixPrune P y l v * matrixPrune P y r v ∧ matrixPrune P y l v * matrixPrune P y r v ≤ 1 :=
        ⟨mul_nonneg (matrix_unit P hP y l v).1 (matrix_unit P hP y r v).1,
          (mul_le_mul (matrix_unit P hP y l v).2 (matrix_unit P hP y r v).2
            (matrix_unit P hP y r v).1 (by norm_num)).trans_eq (one_mul 1)⟩
      have h := kernel_abs P Q hQ e s hδ hf (hPQ e s) hfg
      simp only [matrixPrune, Tree.edges, Nat.cast_add, Nat.cast_one]
      convert h using 1 <;> ring

theorem matrix_loss_bounds (π : Stationary S) (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 < c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) :
    0 ≤ matrixLoss π t P y ∧ matrixLoss π t P y ≤ -Real.log (c ^ t.leaves) := by
  obtain ⟨hl, hu⟩ := matrix_bounds π P hP hc.le y t hf
  have hp : 0 < c ^ t.leaves := pow_pos hc _
  exact ⟨neg_nonneg.mpr (Real.log_nonpos (hp.le.trans hl) hu),
    neg_le_neg (Real.log_le_log hp hl)⟩

theorem matrix_loss_lipschitz [Nonempty S] (π : Stationary S)
    (P Q : E → S → S → ℝ) (hP : Stochastic P) (hQ : Stochastic Q)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hPQ : ∀ e s v, |P e s v - Q e s v| ≤ δ)
    (y : A → S) (t : Tree E A) (hfP : LeafFloor P c t) (hfQ : LeafFloor Q c t) :
    |matrixLoss π t P y - matrixLoss π t Q y| ≤ Fintype.card S * t.edges * δ / c ^ t.leaves := by
  have hp : 0 < c ^ t.leaves := pow_pos hc _
  have h := log_lipschitz hp (matrix_bounds π P hP hc.le y t hfP).1 (matrix_bounds π Q hQ hc.le y t hfQ).1
  have hh := div_le_div_of_nonneg_right (matrix_lipschitz π P Q hP hQ hδ hPQ y t) hp.le
  simpa only [matrixLoss, neg_sub_neg, abs_sub_comm] using h.trans hh

/-- A semigroup lower bound uses P(e), with no mixing-time or upper-length bound. -/
theorem semigroup_pendant_floor (P : ℝ → S → S → ℝ) {e t c : ℝ}
    (he : 0 ≤ e) (het : e ≤ t)
    (hP : ∀ a, 0 ≤ a → Stochastic (fun _ : Unit => P a))
    (hsemigroup : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ s v, P (a + b) s v = ∑ w, P a s w * P b w v)
    (hfloor : ∀ s v, c ≤ P e s v) (s v : S) : c ≤ P t s v := by
  have hte : 0 ≤ t - e := sub_nonneg.mpr het
  have hr := hP (t - e) hte
  have heq : t = (t - e) + e := by ring
  rw [heq, hsemigroup (t - e) e hte he]
  calc c = ∑ w, P (t - e) s w * c := by rw [← Finset.sum_mul, hr.2 () s]; ring
       _ ≤ ∑ w, P (t - e) s w * P e w v :=
         Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hfloor w v) (hr.1 () s w))

theorem markov_uniform_tail {Θ T Ω : Type*} [Nonempty Θ] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype E] [Fintype A] [Fintype T] [MeasurableSpace Ω]
    {N n D q : ℕ} (hN : 0 < N) (hn : 0 < n) (hq : 0 < q)
    (π : Stationary S) (trees : T → Tree E A) (topology : Θ → T)
    (kernels : Θ → E → S → S → ℝ) {c : ℝ} (hc : 0 < c ∧ c < 1)
    (hP : ∀ θ, Stochastic (kernels θ))
    (hfloor : ∀ θ, LeafFloor (kernels θ) c (trees (topology θ)))
    (hleaves : ∀ τ, (trees τ).leaves = n) (hnodes : ∀ τ, (trees τ).edges ≤ D)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → (A → S)) (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ θ, ε + 4 * D * Fintype.card S / (c ^ n * q) <
      |empirical Y (matrixLoss π (trees (topology θ)) (kernels θ)) ω -
        population μ Y (matrixLoss π (trees (topology θ)) (kernels θ))|} ≤
      2 * Fintype.card T * (q + 1 : ℝ) ^ (Fintype.card E * Fintype.card S ^ 2) *
        Real.exp (-2 * N * ε ^ 2 / (-Real.log (c ^ n)) ^ 2) := by
  classical
  let encode : Θ → (E × (S × S)) → ℝ := fun θ i => kernels θ i.1 i.2.1 i.2.2
  have hbox : ∀ θ, Cube (encode θ) := fun θ i => stochastic_entry _ (hP θ) _ _ _
  obtain ⟨net, hnet⟩ := finite_parameter_net topology encode hbox hq
  let score : Θ → (A → S) → ℝ := fun θ => matrixLoss π (trees (topology θ)) (kernels θ)
  let b : ℝ := 2 * D * Fintype.card S / (c ^ n * q)
  have ha : 0 < c ^ n := pow_pos hc.1 _
  have hC : 0 < -Real.log (c ^ n) := neg_pos.mpr (Real.log_neg ha
    (pow_lt_one₀ hc.1.le hc.2 (Nat.ne_of_gt hn)))
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hcover (θ : Θ) : ∃ v, ∀ y, |score θ y - score (net v) y| ≤ b := by
    obtain ⟨v, ht, hv⟩ := hnet θ
    refine ⟨v, fun y => ?_⟩
    have hdist (e : E) (s w : S) : |kernels θ e s w - kernels (net v) e s w| ≤ 2 / (q : ℝ) := hv (e, s, w)
    have hf := hfloor (net v)
    rw [ht] at hf
    have h := matrix_loss_lipschitz π (kernels θ) (kernels (net v)) (hP θ) (hP (net v))
      hc.1 (div_nonneg (by norm_num) hqr.le) hdist y (trees (topology θ)) (hfloor θ) hf
    rw [hleaves] at h
    have hd : ((trees (topology θ)).edges : ℝ) ≤ D := by exact_mod_cast hnodes (topology θ)
    have hb : (Fintype.card S : ℝ) * (trees (topology θ)).edges * (2 / (q : ℝ)) / c ^ n ≤ b := by
      have hm := mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ Fintype.card S by positivity)
      have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ 2 / (q : ℝ) by positivity)
      have hd' := div_le_div_of_nonneg_right hm' ha.le
      convert hd' using 1 <;> dsimp [b] <;> field_simp [hqr.ne', ha.ne'] <;> ring
    dsimp [score]
    rw [ht]
    exact h.trans hb
  have hrange (θ : Θ) (y : A → S) : 0 ≤ score θ y ∧ score θ y ≤ -Real.log (c ^ n) := by
    simpa [score, hleaves] using matrix_loss_bounds π (kernels θ) (hP θ) hc.1 y
      (trees (topology θ)) (hfloor θ)
  have hout := finite_net_tail hN μ Y hY hmeas score net hC hε hrange hcover
  have hb : ε + 2 * b = ε + 4 * D * Fintype.card S / (c ^ n * q) := by dsimp [b]; ring
  rw [hb] at hout
  convert hout using 1
  simp [Fintype.card_prod, Fintype.card_fun, pow_two]
  ring

end UnboundedEdges
