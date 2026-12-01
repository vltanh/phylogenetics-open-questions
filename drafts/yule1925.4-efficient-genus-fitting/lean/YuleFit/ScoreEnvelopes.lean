module
public import YuleFit.Envelopes
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators

lemma directional_score_envelope (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    ∃ D : ℝ, 0≤D ∧ ∀ k : ℕ, ‖dirScore a θ x y k‖ ≤ D*(k+1:ℝ) := by
  obtain ⟨A,hA,boundA⟩ := cutoff_envelope a θ ha hb
  obtain ⟨B,hB,boundB⟩ := shape_envelope a θ ha hb
  let N := ‖x‖*A+‖y‖*B
  have hN : 0≤N := by dsimp [N]; positivity
  have numerator (k : ℕ) : ‖x*partialA a θ k+y*partialShape a θ k‖ ≤ N*(k+1:ℝ)*(1-a)^k := by
    have kp : 1≤(k+1:ℝ) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    calc _ ≤ ‖x*partialA a θ k‖+‖y*partialShape a θ k‖ := norm_add_le _ _
         _ = ‖x‖*‖partialA a θ k‖+‖y‖*‖partialShape a θ k‖ := by simp only [norm_mul]
         _ ≤ ‖x‖*(A*(k+1:ℝ)*(1-a)^k)+‖y‖*(B*(1-a)^k) := by
           gcongr
           · exact boundA k
           · exact boundB k
         _ ≤ ‖x‖*(A*(k+1:ℝ)*(1-a)^k)+‖y‖*(B*(k+1:ℝ)*(1-a)^k) := by
           gcongr
           nlinarith [mul_nonneg hB (sub_nonneg.mpr kp)]
         _ = N*(k+1:ℝ)*(1-a)^k := by dsimp [N]; ring
  refine ⟨N/a^(θ+1),by positivity,fun k => ?_⟩
  have hp := prob_positive_core a θ ha hb hθ k
  rw [dirScore,norm_div,Real.norm_of_nonneg hp.le]
  apply (div_le_iff₀ hp).mpr
  calc _ ≤ N*(k+1:ℝ)*(1-a)^k := numerator k
       _ = (N/a^(θ+1))*(k+1:ℝ)*(a^(θ+1)*(1-a)^k) := by
         field_simp
       _ ≤ (N/a^(θ+1))*(k+1:ℝ)*prob a θ k :=
         mul_le_mul_of_nonneg_left (prob_atom_lower a θ ha hb hθ k) (by positivity)

lemma residual_envelope (a θ x y o b c : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    ∃ D : ℝ, 0≤D ∧ ∀ k : ℕ, ‖fc a θ o b c x y k‖ ≤ D*(k+1:ℝ) := by
  obtain ⟨D,hD,bound⟩ := directional_score_envelope a θ x y ha hb hθ
  refine ⟨D+‖o‖+‖b‖+‖c‖,by positivity,fun k => ?_⟩
  have kp : 1≤(k+1:ℝ) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have ki : ‖if k=0 then c else 0‖ ≤ ‖c‖ := by split <;> simp
  have affine : ‖o+b*(k+1:ℝ)+(if k=0 then c else 0)‖ ≤
      ‖o‖+‖b‖*(k+1:ℝ)+‖c‖ := by
    calc _ ≤ ‖o+b*(k+1:ℝ)‖+‖if k=0 then c else 0‖ := norm_add_le _ _
         _ ≤ (‖o‖+‖b*(k+1:ℝ)‖)+‖c‖ := add_le_add (norm_add_le _ _) ki
         _ = ‖o‖+‖b‖*(k+1:ℝ)+‖c‖ := by
           rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤(k+1:ℝ))]
  calc ‖fc a θ o b c x y k‖ ≤ ‖dirScore a θ x y k‖+
           ‖o+b*(k+1:ℝ)+(if k=0 then c else 0)‖ := norm_sub_le _ _
       _ ≤ D*(k+1:ℝ)+(‖o‖+‖b‖*(k+1:ℝ)+‖c‖) := add_le_add (bound k) affine
       _ ≤ (D+‖o‖+‖b‖+‖c‖)*(k+1:ℝ) := by
         nlinarith [mul_nonneg (norm_nonneg o) (sub_nonneg.mpr kp),
           mul_nonneg (norm_nonneg c) (sub_nonneg.mpr kp)]

lemma geometric_polynomial_summable (a : ℝ) (ha : 0<a) (hb : a<1) :
    Summable (fun k : ℕ => (k+1:ℝ)^2*(1-a)^k) := by
  have hn : ‖1-a‖<1 := by rw [Real.norm_of_nonneg (sub_pos.mpr hb).le]; linarith
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0 := (hasSum_geometric_of_norm_lt_one hn).summable
  convert h2.add ((h1.mul_left 2).add h0) using 1
  ext k
  ring

/-- Theorem `gain`: geometric tails dominate the original squared score residual. -/
theorem residual_summable_core (a θ x y o b c : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    Summable (fun k => prob a θ k*(fc a θ o b c x y k)^2) := by
  obtain ⟨C,hC,boundP⟩ := prob_envelope a θ ha hb hθ
  obtain ⟨D,hD,boundF⟩ := residual_envelope a θ x y o b c ha hb hθ
  apply Summable.of_norm_bounded ((geometric_polynomial_summable a ha hb).mul_left (C*D^2))
  intro k
  calc ‖prob a θ k*(fc a θ o b c x y k)^2‖ =
           ‖prob a θ k‖*‖fc a θ o b c x y k‖^2 := by rw [norm_mul,norm_pow]
       _ ≤ (C*(1-a)^k)*(D*(k+1:ℝ))^2 := by
         gcongr
         · exact boundP k
         · exact boundF k
       _ = (C*D^2)*((k+1:ℝ)^2*(1-a)^k) := by ring

end YuleFit
