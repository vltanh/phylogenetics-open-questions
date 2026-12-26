module
public import AlignmentScores.JCLower

@[expose] public noncomputable section
namespace AlignmentScoresProof.JC
open AlignmentScores

variable {n m : ℕ} {a : ℝ}

lemma scale_pos (hm : 1 ≤ m) (S : ℕ) : 0 < scale m S := by
  unfold scale
  positivity

lemma scale_log (hm : 1 ≤ m) (S : ℕ) :
    - Real.log (scale m S) = (m:ℝ) * Real.log 4 + S * Real.log m := by
  have h : 0 < (m:ℝ) := by positivity
  unfold scale
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    one_div,Real.log_inv,Real.log_inv]
  ring

lemma decay (ha : a ∈ Set.Icc 0 1) (hm : 1 ≤ m) (S : ℕ) :
    a^m * (1-a)^S ≤ ((m:ℝ)⁻¹)^S * (S.factorial:ℝ) := by
  let d := 1-a
  have hd : 0 ≤ d := sub_nonneg.mpr ha.2
  have hp : a^m ≤ Real.exp (-(m*d)) := by
    rw [← mul_neg,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ ha.1 (by linarith [Real.add_one_le_exp (-d),show d = 1-a from rfl]) _
  have ht : (m*d)^S ≤ Real.exp (m*d) * (S.factorial:ℝ) :=
    (div_le_iff₀ (by positivity : 0 < (S.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp _ (by positivity) S)
  have hh : a^m * (m*d)^S ≤ (S.factorial:ℝ) := by
    apply (mul_le_mul hp ht (by positivity) (Real.exp_pos _).le).trans
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have h : 0 < (m:ℝ) := by positivity
  have he : (m:ℝ)⁻¹ * (m*d) = 1 - a := by rw [← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]
  rw [← he,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

lemma small_valid (hm : 1 ≤ m) : (1/4:ℝ) * (m:ℝ)⁻¹ ∈ Set.Icc 0 (1/4:ℝ) := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact ⟨by positivity,mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ h)⟩

lemma small_retention (hm : 1 ≤ m) :
    (1/4:ℝ) ≤ (1-3*(1/4*(m:ℝ)⁻¹))^m := by
  have h : 0 < (m:ℝ) := by positivity
  have hh : -2 ≤ -(3*(1/4*(m:ℝ)⁻¹)) := by linarith [(small_valid hm).2]
  apply le_trans _ (one_add_mul_le_pow hh m)
  field_simp
  linarith

lemma small_lower (hm : 1 ≤ m) {l k : ℕ} (hl : l ≤ k) (e S : ℕ) :
    scale m S * ((1/4:ℝ)^k * ((1/4:ℝ)^(1+k))^e * (1/4:ℝ)^S) ≤
    (1/4 * (1-3*(1/4*(m:ℝ)⁻¹))^e)^(m+l) * (1/4*(m:ℝ)⁻¹)^S := by
  let p := (1/4:ℝ)*(m:ℝ)⁻¹
  have h4 : 0 ≤ (1/4:ℝ) := by norm_num
  have hl' : (1/4:ℝ)^k ≤ (1/4:ℝ)^l :=
    pow_le_pow_of_le_one h4 (by norm_num) hl
  have hd : (1/4:ℝ) ≤ 1-3*p := by unfold p; linarith [(small_valid hm).2]
  have hret : (1/4:ℝ)^(1+k) ≤ (1-3*p)^(m+l) := by
    rw [pow_add,pow_one,pow_add]
    exact mul_le_mul (small_retention hm) (hl'.trans (pow_le_pow_left₀ h4 hd _))
      (by positivity) (pow_nonneg (h4.trans hd) _)
  have hmono := pow_le_pow_left₀ (by positivity) hret e
  have hh : (1/4:ℝ)^k * ((1/4:ℝ)^(1+k))^e ≤ (1/4:ℝ)^l * ((1-3*p)^(m+l))^e :=
    mul_le_mul hl' hmono (by positivity) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (1/4:ℝ)^S)) (scale_pos hm S).le)
  unfold scale p
  rw [mul_pow (1/4:ℝ) _ (m+l),pow_right_comm (1-3*(1/4*(m:ℝ)⁻¹)) e,
    pow_add,mul_pow (1/4:ℝ) _ S]
  exact le_of_eq (by ring)

lemma upper_envelope (t : Tree n) (x : Fin 4) (G H : List (Column n 4))
    (hm : 1 ≤ m) {k : ℕ} (hk : H.length ≤ k)
    {u : JCParameterTree n} (hu : u.valid) (ht : u.topology = t) :
    jcAlignment u (List.replicate m (fun _ => some x) ++ G ++ H) ≤
      scale m (alignmentParsimony t G) * ((alignmentParsimony t G).factorial *
        (4 ^ edges t : ℝ) ^ (G.length + k)) := by
  subst t
  apply (up_total x hu m G H hk).trans
  have h := decay ⟨mass_nn x hu,mass_le x hu⟩ hm (alignmentParsimony u.topology G)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/4:ℝ)^m))
    (by positivity : 0 ≤ ((4 ^ edges u.topology : ℝ) ^ (G.length+k)))).trans
  exact le_of_eq (by unfold scale; ring)

lemma lower_envelope (t : Tree n) (x : Fin 4) (G H : List (Column n 4))
    (hm : 1 ≤ m) {k : ℕ} (hk : H.length ≤ k)
    (hh : ∀ f ∈ H, ∃ state, ∀ i, f i = none ∨ f i = some state) :
    scale m (alignmentParsimony t G) *
      ((1/4:ℝ)^(G.length+k) * ((1/4:ℝ)^(1+(G.length+k)))^edges t *
        (1/4:ℝ)^alignmentParsimony t G) ≤ jcAlignment (uniform (1/4*(m:ℝ)⁻¹) t)
          (List.replicate m (fun _ => some x) ++ G ++ H) := by
  apply le_trans _ (down_total (small_valid hm) t x m G H hh)
  rw [add_assoc m]
  exact small_lower hm (Nat.add_le_add_left hk _) _ _

end AlignmentScoresProof.JC
