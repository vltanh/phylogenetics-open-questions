module

public import SweepTracts.Ignore

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [DecidableEq I]

theorem trace_stable (x y : I → A) (s : List (A → I)) (a : A)
    (h : ∀ i ∈ traceRows x s a, y i = x i) :
    traceRows y s a = traceRows x s a := by
  induction s generalizing a with
  | nil => rfl
  | cons j s ih =>
    rw [traceRows] at h
    rw [traceRows, traceRows, h _ (Finset.mem_insert_self ..),
      ih _ (fun i hi => h i (Finset.mem_insert_of_mem hi))]

theorem core_stable (x y : I → A) (s : List (A → I)) (E F : Finset (A × A))
    (hsub : E ⊆ F) (hcov : covered x s F)
    (h : ∀ i ∈ coreRows x s F, y i = x i) :
    covered y s E ∧ coreRows y s E ⊆ coreRows x s F := by
  have h₁ (z) (hz : z ∈ E) (i) (hi : i ∈ traceRows x s z.1) : y i = x i :=
    h i (Finset.mem_biUnion.mpr ⟨z, hsub hz, Finset.mem_union_left _ hi⟩)
  have h₂ (z) (hz : z ∈ E) (i) (hi : i ∈ traceRows x s z.2) : y i = x i :=
    h i (Finset.mem_biUnion.mpr ⟨z, hsub hz, Finset.mem_union_right _ hi⟩)
  constructor
  · intro z hz
    rw [trace_preserve x y s _ (h₁ z hz), trace_preserve x y s _ (h₂ z hz)]
    exact hcov z (hsub hz)
  · intro i hi
    obtain ⟨z,hz,hz'⟩ := Finset.mem_biUnion.mp hi
    rw [trace_stable x y s _ (h₁ z hz), trace_stable x y s _ (h₂ z hz)] at hz'
    exact Finset.mem_biUnion.mpr ⟨z,hsub hz,hz'⟩

variable [DecidableEq A] [Fintype I] [Fintype A]
variable (w : I → A → ℝ) (r t s : List (A → I)) (a b : A) (δ : ℝ)

omit [DecidableEq I] [Fintype I] [Fintype A] in
private theorem retain_product (hw : ∀ i c, 0 ≤ w i c) (hδ : 0 ≤ δ)
    (x : I → A) (T : Finset I) :
    Real.exp (-δ * T.card) ≤ ∏ i ∈ T, retained w δ x i (x i) := by
  rw [mul_comm, Real.exp_natCast_mul, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => ?_)
  simp only [retained, ↓reduceIte, le_add_iff_nonneg_right]
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))) (hw _ _)

private theorem hold_next (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1)
    (hδ : 0 ≤ δ) (hs : separate r t s)
    (n : ℕ) (x : I → A) (E F : Finset (A × A)) (hsub : E ⊆ F) :
    future w (fun y => visits w r t a b δ n y E * hold x s ((n+1:ℕ)*δ) F) δ x ≤
    future w (fun y => visits w r t a b δ n y E * hold y s (n*δ) E) δ x := by
  classical
  let f (y) := visits w r t a b δ n y E
  let T := coreRows x s F
  have hr := (reset_reversible w hw δ hδ).2.1 x
  have hf (y) : 0 ≤ f y := visits_nonneg w r t a b δ hw hδ n y E
  have hpos (y) : 0 ≤ hold y s (n*δ) E := by unfold hold; split <;> positivity
  by_cases hc : covered x s F
  · have hi : ∀ i ∈ T, ∀ y c, f (Function.update y i c) = f y := by
      intro i hi y c
      refine visits_ignore w hw' δ r t a b n y E i c ?_
      obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hi
      have hstep : ∃ j ∈ s, ∃ u, i = j u := by
        rcases Finset.mem_union.mp hz with h | h <;> exact trace_support _ _ _ i h
      obtain ⟨j,hj,u,rfl⟩ := hstep
      exact fun k hk v => hs j hj k hk u v
    let g (y : I → A) := f y * if ∀ i ∈ T, y i = x i then 1 else 0
    let a' := Real.exp (-(n*δ) * T.card)
    refine le_trans (b := future w g δ x * a') ?_ ?_
    · have hfix : future w g δ x = future w f δ x * ∏ i ∈ T, retained w δ x i (x i) :=
        fixed_rows w hw' δ x T f hi
      rw [hfix]
      have hp : 0 ≤ future w f δ x := Finset.sum_nonneg fun _ _ => mul_nonneg (hr _) (hf _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (retain_product w δ hw hδ x T) hp) (Real.exp_pos _).le)
      rw [mul_assoc, show Real.exp (-δ*T.card) * a' = hold x s ((n+1:ℕ)*δ) F by
        unfold a' hold
        rw [ite_eq_left hc, ← Real.exp_add]
        unfold T
        congr 1
        push_cast
        ring]
      unfold future f
      simp [Finset.sum_mul, mul_assoc]
    · unfold future
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hr y)
      unfold g
      split
      next h =>
        obtain ⟨hcov, hsub'⟩ := core_stable x y s E F hsub hc h
        rw [mul_one]
        apply mul_le_mul_of_nonneg_left _ (hf y)
        unfold hold a'
        rw [ite_eq_left hcov]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (by exact_mod_cast Finset.card_le_card hsub')
          (neg_nonpos.mpr (by positivity))
      next => simpa using mul_nonneg (hf y) (hpos y)
  · refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hr y)
    simpa [hold, hc, f] using mul_nonneg (hf y) (hpos y)

theorem grid_events (C : (I → A) → Bool)
    (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (hδ : 0 ≤ δ)
    (hs : separate r t s) (hc : conclusive C r t s a b) (n : ℕ) (x : I → A) :
    mean (visits w r t a b δ n x) (hold x s (n*δ)) ≤ grid w C δ n x := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [mean, visits, grid, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Nat.cast_zero, hold, score]
    split
    next he =>
      have h := hc x (he _ (Finset.mem_singleton_self _))
      simp [h]
    next => split <;> norm_num
  | succ n ih =>
    rw [visits_step, grid]
    cases hx : C x
    · have hf (E : Finset (A × A)) : ¬ covered x s (insert (entry r t a b x) E) := by
        intro h
        exact Bool.false_ne_true (hx.symm.trans (hc x (h _ (Finset.mem_insert_self ..))))
      simp [hold, hf, mean, future, score, hx]
    · rw [show score C x = 1 by simp [score, hx], one_mul]
      refine le_trans (b := future w (fun y =>
        mean (visits w r t a b δ n y) (hold y s (n*δ))) δ x) ?_ ?_
      · simp only [future, mean, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun E _ => hold_next w r t s a b δ hw hw' hδ hs n x E
          _ (Finset.subset_insert ..)
      · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y)
          ((reset_reversible w hw δ hδ).2.1 _ _)

/-- `lem:grid` Agreement probability along the whole grid. -/
theorem grid_survival (C : (I → A) → Bool)
    (hw : ∀ i c, 0 ≤ w i c) (hw' : ∀ i, ∑ c, w i c = 1) (hδ : 0 ≤ δ)
    (hs : separate r t s) (hc : conclusive C r t s a b)
    (n : ℕ) (x : I → A) (f : A) (hf : carriers x s Set.univ f) :
    Real.exp (-2 * s.length * (n*δ) *
      (1 + (r.length + (t.length:ℝ)) * (n*δ))) ≤ grid w C δ n x := by
  classical
  have h (E : Finset (A × A)) : covered x s E := fun z _ =>
    (founder x s _ _ hf z.1 trivial).trans (founder x s _ _ hf z.2 trivial).symm
  refine le_trans ?_ (grid_events w r t s a b δ C hw hw' hδ hs hc n x)
  simp only [mean, hold, h, ↓reduceIte]
  exact simultaneous_capture (visits w r t a b δ n x) id x s f _ _
    (visits_nonneg w r t a b δ hw hδ n x) (visits_mass w r t a b δ hw' n x)
    hf (by positivity) (visits_bound w r t a b δ hw hw' hδ n x)

end SweepTracts
