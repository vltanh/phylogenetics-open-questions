module

public import ReticulationMoments.Positive

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open scoped Classical

variable {J : Type} [Fintype R] [Fintype J]

lemma square_terms (a : J → R → ℕ) (c : J → ℝ) (g : Point R) :
    series a c g * series a c g =
      ∑ z : J × J, (c z.1 * c z.2) * monoTerm (a z.1 + a z.2) g := by
  unfold series
  rw [Fintype.sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [monoTerm,Pi.add_apply,pow_add,prod_mul_distrib]
  ring

lemma rank_test (L : (Point R → ℝ) → ℝ) (rule : Rule L)
    (a : J → R → ℕ) (ha : Function.Injective a)
    (pd : ∀ c, (∃ g, series a c g ≠ 0) → 0 < L (fun g => series a c g * series a c g))
    {k : ℕ}
    (nodes : Fin k → Point R) (weight : Fin k → ℝ)
    (exactMean : ∀ i j, L (monoTerm (a i + a j)) =
      evalAt nodes weight (monoTerm (a i + a j))) :
    Fintype.card J ≤ k := by
  let E : (J → ℝ) →ₗ[ℝ] (Fin k → ℝ) := {
    toFun := fun c i => series a c (nodes i)
    map_add' := by
      intro c d
      ext i
      simp [series, add_mul,sum_add_distrib]
    map_smul' := by
      intro t c
      ext i
      simp [series, mul_sum,mul_assoc] }
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    apply separates a ha c
    by_contra! bad
    have pos := pd c bad
    let sq := fun g => series a c g * series a c g
    have agree : L sq = evalAt nodes weight sq := by
      let f := fun z : J × J => monoTerm (a z.1 + a z.2)
      let w := fun z : J × J => c z.1 * c z.2
      have cf : ∀ z, Continuous (f z) := fun _ => mono_continuous _
      unfold sq
      rw [funext (square_terms a c),rule w f cf,eval_rule nodes weight w f cf]
      exact sum_congr rfl fun z _ => congrArg (w z * ·) (exactMean z.1 z.2)
    have eq : evalAt nodes weight sq = 0 := by
      apply sum_eq_zero
      intro j _
      have zero : series a c (nodes j) = 0 := congrFun hc j
      simp [sq,zero]
    exact pos.ne (agree.trans eq).symm
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

variable [Fintype I] [DecidableEq R] [∀ i, Fintype (X i)]

theorem signed_atom_lower_bound (model : Model R I X) (μ : Law R) (full : FullSupport μ)
    (left : hasLeftInverse model) {k : ℕ}
    (nodes : Fin k → Point R) (weight : Fin k → ℝ)
    (obs : ∀ x, observedLaw model μ x = finiteObservation model nodes weight x) :
    (∏ r : R, atomCount model r) ≤ k := by
  let A := (r : R) → Fin (atomCount model r)
  let a (j : A) (r : R) := (j r).val
  have ha : Function.Injective a := by
    intro i j eq
    exact funext fun r => Fin.ext (congrFun eq r)
  have all := inverse model left (expect_rule μ) (eval_rule nodes weight) obs
  have good (i j : A) : ∀ r, (a i + a j) r ≤ degree model r := by
    intro r
    have hi := (i r).isLt
    have hj := (j r).isLt
    unfold atomCount at hi hj
    change (i r).val + (j r).val ≤ _
    omega
  have card := rank_test (expect μ) (expect_rule μ) a ha
    (fun c => positive_square μ full (series_continuous a c)) nodes weight (fun i j => all _ (good i j))
  simpa [A,Fintype.card_pi] using card

end

end ReticulationMoments.Proof
