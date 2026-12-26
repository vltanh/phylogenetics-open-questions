module
public import AlignmentMargins.Projection
public import AlignmentMargins.Split
public import AlignmentMargins.Reference

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

open MeasureTheory ProbabilityTheory

/-- `thm:predict` The sampling event for a fixed mask with pair-specific sample sizes. -/
lemma mask_noise {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] {N : ℕ} (hN : 0 < N) (hI : Fintype.card I ≤ N) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (p : I → ℝ) (L : I → ℕ) (hL : ∀ i, 0 < L i)
    (X : (i : I) → Fin (L i) → Ω → ℝ)
    (hi : ∀ i, iIndepFun (X i) μ) (hmeas : ∀ i k, AEMeasurable (X i k) μ)
    (hb : ∀ i k, ∀ᵐ ω ∂μ, X i k ω ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i k, (∫ z, X i k z ∂μ) = p i) :
    μ.real {ω | ∃ i, Real.sqrt (Real.log (((2*N:ℕ):ℝ)/δ) / (2*L i)) <
      |(∑ k, X i k ω) / L i - p i|} ≤ δ := by
  have hw := union_estimate (μ := μ) (fun i => {ω |
      Real.sqrt (Real.log (((2*N:ℕ):ℝ)/δ) / (2*L i)) <
      |(∑ k, X i k ω) / L i - p i|}) (δ/N)
    (fun i => bounded_pair_noise (hL i) hN hd hd' _ _ (hi i) (hmeas i) (hb i) (hp i))
  exact hw.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hI :
    (Fintype.card I:ℝ) ≤ N) (by positivity : 0 ≤ δ/N)).trans_eq (mul_div_cancel₀ δ (by positivity)))

lemma corr_box {n : ℕ} (M : Model n) (i j : Fin n) : 0 < corr M i j ∧ corr M i j ≤ 1 := by
  have hp (v) : 0 < (if (i ∈ splitSide M v) ≠ (j ∈ splitSide M v) then M.theta v else 1) := by
    split
    · exact M.positive v
    · exact one_pos
  refine ⟨prod_pos (fun v _ => hp v),prod_le_one₀ (fun v _ => (hp v).le) ?_⟩
  intro v _
  split
  · exact (M.belowOne v).le
  · exact le_rfl

lemma corr_interval {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (i j : Fin n) (a t : ℝ)
    (h : |a - ((q-1:ℝ)/q)*(1-corr M i j)| ≤ t) :
    max 0 (1-(q:ℝ)/(q-1:ℝ)*(a+t)) ≤ corr M i j ∧
      corr M i j ≤ min 1 (1-(q:ℝ)/(q-1:ℝ)*(a-t)) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hs : 0 < (q:ℝ)/(q-1:ℝ) := div_pos (by positivity) (by linarith)
  have he : (q:ℝ)/(q-1:ℝ) * (((q-1:ℝ)/q)*(1-corr M i j)) = 1-corr M i j := by
    field_simp
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h₃ := mul_le_mul_of_nonneg_left h₁ hs.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hs.le
  obtain ⟨hp,hc⟩ := corr_box M i j
  exact ⟨max_le hp.le (by linarith),le_min hc (by linarith)⟩

lemma product_criterion {n : ℕ} (M : Model n) (a b c d : Fin n)
    (L U : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, 0 ≤ L i j ∧ L i j ≤ corr M i j ∧ corr M i j ≤ U i j)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ corr M c d)
    (h : U a c * U b d < L a b * r) :
    modelDistance M a b + modelDistance M c d < modelDistance M a c + modelDistance M b d := by
  have hl := mul_le_mul (hbound a b).2.1 hr' hr (corr_box M a b).1.le
  have hu := mul_le_mul (hbound a c).2.2 (hbound b d).2.2 (corr_box M b d).1.le
    ((corr_box M a c).1.le.trans (hbound a c).2.2)
  have hm := Real.log_lt_log (mul_pos (corr_box M a c).1 (corr_box M b d).1)
    (hu.trans_lt (h.trans_le hl))
  rw [Real.log_mul (corr_box M a c).1.ne' (corr_box M b d).1.ne',
    Real.log_mul (corr_box M a b).1.ne' (corr_box M c d).1.ne'] at hm
  unfold modelDistance
  linarith

/-- `thm:predict` The split certificate in products of correlation bounds. -/
lemma cut_product {n : ℕ} (M : Model n) (A : Finset (Fin n))
    (ha : 2 ≤ A.card) (hb : A.card + 2 ≤ n)
    (L U : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, 0 ≤ L i j ∧ L i j ≤ corr M i j ∧ corr M i j ≤ U i j)
    (hcuts : ∀ X Y : Finset (Fin n), X.Nonempty → X ⊂ A → Y.Nonempty → Y ⊂ Aᶜ →
      ∃ a b c d, a ∈ X ∧ b ∈ A \ X ∧ c ∈ Y ∧ d ∈ Aᶜ \ Y ∧
        min (U a c * U b d) (U a d * U b c) < L a b * L c d) :
    internalSplit M A := by
  have he (i j) : modelDistance M i j = modelDistance M j i := by
    simp only [modelDistance,model_corr_symm M i j]
  apply split_cut_certificate M A ha hb (modelDistance M) (modelDistance M)
    (fun _ _ => ⟨le_rfl,le_rfl⟩)
  intro X Y hx hx' hy hy'
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h⟩ := hcuts X Y hx hx' hy hy'
  refine ⟨a,b,c,d,h₁,h₂,h₃,h₄,?_⟩
  rcases min_lt_iff.mp h with h | h
  · exact lt_max_of_lt_left (product_criterion M a b c d _ _ hbound (hbound c d).1 (hbound c d).2.1 h)
  · have h' := product_criterion M a b d c L U hbound (hbound c d).1
      (by rw [model_corr_symm M d c]; exact (hbound c d).2.1) h
    rw [he d c] at h'
    exact lt_max_of_lt_right h'

end AlignmentMarginsProof
