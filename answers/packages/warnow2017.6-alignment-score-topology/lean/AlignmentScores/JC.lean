module
public import AlignmentScores.JCScale

@[expose] public noncomputable section
namespace AlignmentScoresProof
open AlignmentScores JC

private lemma jc_sandwich {n : ℕ} (t : Tree n) (G : List (Column n 4))
    {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (lower : ∃ u : JCParameterTree n, u.topology = t ∧ u.valid ∧ z*a ≤ jcAlignment u G)
    (upper : ∀ u : JCParameterTree n, u.topology = t → u.valid → jcAlignment u G ≤ z*b) :
    |jcNegLogOpt t G + Real.log z| ≤ |Real.log a| + |Real.log b| := by
  let S := {v | ∃ u : JCParameterTree n, u.topology = t ∧ u.valid ∧
    0 < jcAlignment u G ∧ v = -Real.log (jcAlignment u G)}
  obtain ⟨u,ht,hu,hl⟩ := lower
  have hp := (mul_pos hz ha).trans_le hl
  have hmem : -Real.log (jcAlignment u G) ∈ S := ⟨_,ht,hu,hp,rfl⟩
  have hlow : ∀ s ∈ S, -(Real.log z + Real.log b) ≤ s := by
    rintro _ ⟨v,hvt,hv,hpos,rfl⟩
    rw [← Real.log_mul hz.ne' hb.ne']
    exact neg_le_neg (Real.log_le_log hpos (upper v hvt hv))
  have hlo := le_csInf ⟨_,hmem⟩ hlow
  have hhi := csInf_le (show BddBelow S from ⟨_,hlow⟩) hmem
  have hupp := Real.log_le_log (mul_pos hz ha) hl
  rw [Real.log_mul hz.ne' ha.ne'] at hupp
  change |sInf S + Real.log z| ≤ _
  rw [abs_le]
  constructor
  · linarith [le_abs_self (Real.log b),abs_nonneg (Real.log a)]
  · linarith [neg_le_abs (Real.log a),abs_nonneg (Real.log b)]

/-- Lemma (`lem:likelihood`). Constant-column padding has uniformly bounded log error for every positive padding length. -/
theorem constant_padding_bound {n : ℕ} (t : Tree n) (columns : List (Column n 4))
    (x : Fin 4) (m₀ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (boundary : List (Column n 4)),
      1 ≤ m → boundary.length ≤ m₀ →
      (∀ f ∈ boundary, ∃ state, ∀ i, f i = none ∨ f i = some state) →
      |jcNegLogOpt t (List.replicate m ((fun _ => some x) : Column n 4) ++ columns ++ boundary)
        - (m : ℝ) * Real.log 4
        - (alignmentParsimony t columns : ℝ) * Real.log m| ≤ C := by
  let a := (1/4:ℝ)^(columns.length+m₀) * ((1/4:ℝ)^(1+(columns.length+m₀)))^edges t *
    (1/4:ℝ)^alignmentParsimony t columns
  let b := ((alignmentParsimony t columns).factorial:ℝ) *
    (4 ^ edges t : ℝ) ^ (columns.length + m₀)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨|Real.log a| + |Real.log b|,by positivity,?_⟩
  intro m H hm hk hh
  rw [sub_sub,← scale_log hm,sub_neg_eq_add]
  apply jc_sandwich t _ ha hb (scale_pos hm _)
  · exact ⟨_,uniform_topology _ _,uniform_valid (small_valid hm) t,
      lower_envelope t x columns H hm hk hh⟩
  exact fun _ ht hu => upper_envelope t x columns H hm hk hu ht

/-- Lemma (`lem:likelihood`). Uniform common-mechanism Jukes–Cantor likelihood asymptotics. -/
theorem constant_padding_likelihood {n : ℕ} (t : Tree n) (_ht : t.valid)
    (columns : List (Column n 4)) (x : Fin 4) (m₀ : ℕ) :
    ∃ (C : ℝ) (cutoff : ℕ), ∀ (m : ℕ) (boundary : List (Column n 4)),
      cutoff ≤ m → 3 ≤ m → boundary.length ≤ m₀ →
      (∀ f ∈ boundary, ∃ state, ∀ i, f i = none ∨ f i = some state) →
      |jcNegLogOpt t (List.replicate m ((fun _ => some x) : Column n 4) ++ columns ++ boundary)
        - (m : ℝ) * Real.log 4
        - (alignmentParsimony t columns : ℝ) * Real.log m|
        ≤ C * (1 + Real.log (Real.log m)) := by
  obtain ⟨C,hC,hh⟩ := constant_padding_bound t columns x m₀
  refine ⟨C,1,?_⟩
  intro m H hm h3 hk hb
  apply (hh m H hm hk hb).trans
  have h3' : (3:ℝ) ≤ m := by exact_mod_cast h3
  have hlog : 1 ≤ Real.log m :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans h3')
  exact le_mul_of_one_le_right hC (le_add_of_nonneg_right (Real.log_nonneg hlog))

end AlignmentScoresProof
