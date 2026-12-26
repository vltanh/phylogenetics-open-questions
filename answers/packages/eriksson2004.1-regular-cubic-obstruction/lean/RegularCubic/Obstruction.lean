module

public import RegularCubic.Model

@[expose] public section

open scoped BigOperators

namespace RegularCubic

noncomputable def monomialImage {α β : Type*} (grade : α → β →₀ ℕ) (𝕜 : Type*) [Field 𝕜] :
    MvPolynomial α 𝕜 →+* MvPolynomial β 𝕜 :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun a => MvPolynomial.monomial (grade a) 1)

noncomputable def quadraticRelations {α β : Type*} (grade : α → β →₀ ℕ)
    (𝕜 : Type*) [Field 𝕜] : Set (MvPolynomial α 𝕜) :=
  {p | p ∈ RingHom.ker (monomialImage grade 𝕜) ∧ ∀ m ∈ p.support, exponentDegree m ≤ 2}

noncomputable def restrictGrade {α β : Type*} (grade : α → β →₀ ℕ)
    (target : β →₀ ℕ) (𝕜 : Type*) [Field 𝕜] : MvPolynomial α 𝕜 →+* Polynomial 𝕜 := by
  classical
  exact MvPolynomial.eval₂Hom Polynomial.C
    (fun a => if grade a = target then Polynomial.X else 0)

private theorem monomialImage_monomial {α β 𝕜 : Type*} [Field 𝕜]
    (grade : α → β →₀ ℕ) (m : α →₀ ℕ) (a : 𝕜) :
    monomialImage grade 𝕜 (MvPolynomial.monomial m a) =
      MvPolynomial.monomial (exponentGrade grade m) a := by
  classical
  unfold monomialImage exponentGrade
  rw [MvPolynomial.eval₂Hom_monomial]
  simp only [MvPolynomial.monomial_pow, one_pow, Finsupp.prod, Finsupp.sum]
  have product (s : Finset α) :
      (∏ b ∈ s, MvPolynomial.monomial (m b • grade b) (1 : 𝕜)) =
        MvPolynomial.monomial (∑ b ∈ s, m b • grade b) (1 : 𝕜) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, MvPolynomial.monomial_mul_monomial,
        mul_one]
  rw [product, MvPolynomial.C_mul_monomial, mul_one]

private theorem restricted_monomial {α β 𝕜 : Type*} [Field 𝕜] (grade : α → β →₀ ℕ)
    (target : β →₀ ℕ) (m : α →₀ ℕ) (a : 𝕜) :
    restrictGrade grade target 𝕜 (MvPolynomial.monomial m a) =
      @ite (Polynomial 𝕜) (onlyGrade grade target m) (Classical.propDecidable _)
        (Polynomial.monomial (exponentDegree m) a) 0 := by
  classical
  unfold restrictGrade
  rw [MvPolynomial.eval₂Hom_monomial]
  by_cases h : onlyGrade grade target m
  · rw [ite_eq_left h]
    have hp : (∏ b ∈ m.support, (if grade b = target then (Polynomial.X : Polynomial 𝕜) else 0) ^ m b) =
        (Polynomial.X : Polynomial 𝕜) ^ exponentDegree m := by
      refine (Finset.prod_congr rfl (fun b hb => ?_)).trans
        (Finset.prod_pow_eq_pow_sum _ _ _)
      rw [ite_eq_left (h b hb)]
    rw [Finsupp.prod, hp, Polynomial.C_mul_X_pow_eq_monomial]
  · rw [ite_eq_right h]
    unfold onlyGrade at h
    push Not at h
    obtain ⟨b, hb, hne⟩ := h
    rw [Finsupp.prod, Finset.prod_eq_zero hb, mul_zero]
    rw [ite_eq_right hne, zero_pow (Finsupp.mem_support_iff.mp hb)]

private theorem grade_when_restricted {α β : Type*} (grade : α → β →₀ ℕ)
    {target : β →₀ ℕ} {m : α →₀ ℕ} (h : onlyGrade grade target m) :
    exponentGrade grade m = exponentDegree m • target := by
  unfold exponentGrade exponentDegree
  simp only [Finsupp.sum, ← Finset.sum_nsmul_assoc]
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a ha]

private theorem restrict_kills_quadratic {α β 𝕜 : Type*} [Field 𝕜]
    (grade : α → β →₀ ℕ) (target : β →₀ ℕ)
    (hiso : ∀ m : α →₀ ℕ, exponentDegree m ≤ 2 → ∀ k ≤ 2,
      exponentGrade grade m = k • target → onlyGrade grade target m ∧ exponentDegree m = k)
    {p : MvPolynomial α 𝕜} (hp : p ∈ quadraticRelations grade 𝕜) :
    p ∈ RingHom.ker (restrictGrade grade target 𝕜) := by
  classical
  rcases hp with ⟨hp, hdeg⟩
  rw [RingHom.mem_ker] at hp ⊢
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  have hin : ∀ k ≤ 2, (∑ m ∈ p.support,
      if exponentGrade grade m = k • target then p.coeff m else 0) = 0 := by
    intro k _
    have hs := congrArg
      (fun q : MvPolynomial α 𝕜 => (monomialImage grade 𝕜 q).coeff (k • target))
      (MvPolynomial.as_sum p)
    simp only [hp, AddMonoidAlgebra.coeff_zero, map_sum, monomialImage_monomial,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hs
    exact hs.symm
  rw [Polynomial.coeff_zero]
  have hs := congrArg
    (fun q : MvPolynomial α 𝕜 => (restrictGrade grade target 𝕜 q).coeff k)
    (MvPolynomial.as_sum p)
  rw [hs]
  simp only [map_sum, Polynomial.finsetSum_coeff, restricted_monomial]
  by_cases hk : k ≤ 2
  · refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) (hin k hk)
    by_cases hg : exponentGrade grade m = k • target
    · obtain ⟨hgood, heq⟩ := hiso m (hdeg m hm) k hk hg
      simp [hg, hgood, heq]
    · by_cases hgood : onlyGrade grade target m
      · have hne : exponentDegree m ≠ k := fun h =>
          hg ((grade_when_restricted grade hgood).trans (congrArg (fun n : ℕ => n • target) h))
        simp [hg, hgood, Ne.symm hne]
      · simp [hg, hgood]
  · apply Finset.sum_eq_zero
    intro m hm
    have hne : k ≠ exponentDegree m := by have h := hdeg m hm; omega
    by_cases hg : onlyGrade grade target m <;> simp [hg, hne]

theorem obstruction_from_graded_monomials {α β : Type*} (𝕜 : Type*) [Field 𝕜]
    (grade : α → β →₀ ℕ) (target : β →₀ ℕ)
    (hiso : ∀ m : α →₀ ℕ, exponentDegree m ≤ 2 → ∀ k ≤ 2,
      exponentGrade grade m = k • target → onlyGrade grade target m ∧ exponentDegree m = k)
    (x y : α →₀ ℕ) (hsame : exponentGrade grade x = exponentGrade grade y)
    (hx : onlyGrade grade target x) (hy : ¬ onlyGrade grade target y) :
    Ideal.span (quadraticRelations grade 𝕜) ≠ RingHom.ker (monomialImage grade 𝕜) := by
  classical
  let p : MvPolynomial α 𝕜 := MvPolynomial.monomial x 1 - MvPolynomial.monomial y 1
  have hp : p ∈ RingHom.ker (monomialImage grade 𝕜) := by
    rw [RingHom.mem_ker]
    simp [p, map_sub, monomialImage_monomial, hsame]
  have hnot : p ∉ RingHom.ker (restrictGrade grade target 𝕜) := by
    rw [RingHom.mem_ker]
    change restrictGrade grade target 𝕜
      (MvPolynomial.monomial x 1 - MvPolynomial.monomial y 1) ≠ 0
    rw [map_sub, restricted_monomial, restricted_monomial, ite_eq_left hx, ite_eq_right hy, sub_zero]
    exact fun h => one_ne_zero ((Polynomial.monomial_eq_zero_iff _ _).mp h)
  have hspan : Ideal.span (quadraticRelations grade 𝕜) ≤
      RingHom.ker (restrictGrade grade target 𝕜) :=
    Ideal.span_le.mpr fun _ h => restrict_kills_quadratic grade target hiso h
  intro he
  exact hnot (hspan (he.symm ▸ hp))


private theorem image_is_monomialImage {edges : ℕ} (parent : Parents edges)
    (𝕜 : Type*) [Field 𝕜] : image parent 𝕜 = monomialImage (columnExponent parent) 𝕜 := by
  unfold image monomialImage
  congr 1
  funext σ
  rw [MvPolynomial.monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem toric_obstruction_given_grades {edges : ℕ} (parent : Parents edges)
    (𝕜 : Type*) [Field 𝕜] (target : Fin 4 →₀ ℕ)
    (hiso : ∀ m : State edges →₀ ℕ, exponentDegree m ≤ 2 → ∀ k ≤ 2,
      exponentGrade (columnExponent parent) m = k • target →
        onlyGrade (columnExponent parent) target m ∧ exponentDegree m = k)
    (x y : State edges →₀ ℕ)
    (hsame : exponentGrade (columnExponent parent) x = exponentGrade (columnExponent parent) y)
    (hx : onlyGrade (columnExponent parent) target x)
    (hy : ¬onlyGrade (columnExponent parent) target y) :
    Ideal.span (lowDegree parent 𝕜) ≠ toricIdeal parent 𝕜 := by
  have hk : toricIdeal parent 𝕜 = RingHom.ker (monomialImage (columnExponent parent) 𝕜) := by
    unfold toricIdeal
    rw [image_is_monomialImage]
  have hlow : lowDegree parent 𝕜 = quadraticRelations (columnExponent parent) 𝕜 := by
    unfold lowDegree quadraticRelations exponentDegree
    rw [hk]
  rw [hlow, hk]
  exact obstruction_from_graded_monomials 𝕜 _ target hiso x y hsame hx hy

end RegularCubic
