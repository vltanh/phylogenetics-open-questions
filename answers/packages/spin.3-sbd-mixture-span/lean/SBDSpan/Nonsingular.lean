import SBDSpan.Binary
import SBDSpan.Variable
import ATRSpan.Nonsingular

/-! The SBD star spans are unchanged when every edge matrix must be
nonsingular. The proof uses an actual polynomial family of stationary kernels
and exact linear algebra; it does not put limit points into the model. -/
noncomputable section
open scoped BigOperators Polynomial
namespace SBDSpan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def nonsingularStarSet (π : κ → ℝ) : Set (Tensor ι κ) :=
  {p | ∃ M : ι → Matrix κ κ ℝ,
    PositiveStationary π M ∧ (∀ i, (M i).det ≠ 0) ∧ p = star π M}

def nonsingularStarSpan (π : κ → ℝ) : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (nonsingularStarSet π)

theorem regularize_positiveStationary (π : κ → ℝ) (M : ι → Matrix κ κ ℝ)
    (hM : PositiveStationary π M) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    PositiveStationary π (fun i => ATRSpan.regularize (M i) t) := by
  rcases hM with ⟨hpos, hsto, hsta⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i a b
    simp only [ATRSpan.regularize_apply]
    have hleft : 0 < (1-t) * M i a b :=
      mul_pos (sub_pos.mpr ht.2) (hpos i a b)
    have hright : 0 ≤ t * (if a = b then (1 : ℝ) else 0) := by
      have ht0 := ht.1
      split_ifs <;> positivity
    linarith
  · intro i a
    simp_rw [ATRSpan.regularize_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsto i a, mul_one]
    simp [Finset.mul_sum, mul_ite]
  · intro i b
    simp_rw [ATRSpan.regularize_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have hleft : (∑ a, π a * ((1-t) * M i a b)) = (1-t) * π b := by
      rw [← hsta i b, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hright : (∑ a, π a * (t * (if a = b then (1 : ℝ) else 0))) = t * π b := by
      simp [mul_ite, ite_mul, mul_comm]
    rw [hleft, hright]
    ring

def starPolynomial (π : κ → ℝ) (M : ι → Matrix κ κ ℝ)
    (x : ι → κ) : ℝ[X] :=
  ∑ r, Polynomial.C (π r) * ∏ i, ATRSpan.kernelPolynomial (M i) r (x i)

theorem eval_starPolynomial (π : κ → ℝ) (M : ι → Matrix κ κ ℝ)
    (t : ℝ) (x : ι → κ) :
    (starPolynomial π M x).eval t = star π (fun i => ATRSpan.regularize (M i) t) x := by
  simp [starPolynomial, star, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    ATRSpan.eval_kernelPolynomial]

/-- Every positive stationary star law is a finite linear combination of
positive stationary star laws with all edge determinants nonzero. -/
theorem star_mem_nonsingularStarSpan (π : κ → ℝ) (M : ι → Matrix κ κ ℝ)
    (hM : PositiveStationary π M) : star π M ∈ nonsingularStarSpan π := by
  let D : ℝ[X] := ∏ i, (ATRSpan.kernelPolynomial (M i)).det
  have hD (t : ℝ) : D.eval t = ∏ i, (ATRSpan.regularize (M i) t).det := by
    simp [D, Polynomial.eval_prod, ATRSpan.eval_kernelPolynomial_det]
  have hn : D ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (1 : ℝ)) h
    simpa [hD] using he
  let S : Set ℝ := Set.Ioo 0 1 \ {t | D.IsRoot t}
  have hS : S.Infinite :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff
      (Polynomial.finite_setOfPred_isRoot hn)
  have hmem : ∀ t ∈ S, (fun x => (starPolynomial π M x).eval t) ∈
      nonsingularStarSpan π := by
    intro t ht
    have hgood := regularize_positiveStationary π M hM t ht.1
    have hprod : (∏ i, (ATRSpan.regularize (M i) t).det) ≠ 0 := by
      simpa only [Polynomial.IsRoot, hD, Set.mem_setOf_eq] using ht.2
    have hdet (i : ι) : (ATRSpan.regularize (M i) t).det ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
    apply Submodule.subset_span
    refine ⟨_, hgood, hdet, ?_⟩
    funext x
    exact eval_starPolynomial π M t x
  have h := ATRSpan.polynomialCurve_mem (nonsingularStarSpan π)
    (starPolynomial π M) S hS hmem 0
  simpa only [eval_starPolynomial, ATRSpan.regularize_zero] using h

theorem nonsingularStarSpan_eq (π : κ → ℝ) :
    nonsingularStarSpan (ι := ι) π = starSpan π := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨M, hM, hdet, rfl⟩
    exact Submodule.subset_span ⟨M, hM, rfl⟩
  · apply Submodule.span_le.mpr
    rintro p ⟨M, hM, rfl⟩
    exact star_mem_nonsingularStarSpan π M hM

def SignedNonsingularStarMixture (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ nonsingularStarSet π) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

theorem nonsingular_star_mass (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (p : Tensor ι κ) (hp : p ∈ nonsingularStarSet π) : mass p = 1 := by
  obtain ⟨M, hM, hdet, rfl⟩ := hp
  exact mass_star π hs M hM

theorem signedNonsingularStarMixture_iff_span (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (p : Tensor ι κ) :
    SignedNonsingularStarMixture π p ↔ mass p = 1 ∧ p ∈ nonsingularStarSpan π := by
  classical
  constructor
  · rintro ⟨c, t, ht, hc, rfl⟩
    constructor
    · rw [mass_sum]
      simp_rw [mass_smul]
      calc
        (∑ q ∈ t, c q * mass q) = ∑ q ∈ t, c q :=
          Finset.sum_congr rfl (fun q hq => by
            rw [nonsingular_star_mass π hs q (ht q hq), mul_one])
        _ = 1 := hc
    · exact Submodule.sum_mem _ fun q hq =>
        Submodule.smul_mem _ _ (Submodule.subset_span (ht q hq))
  · rintro ⟨hmass, hspan⟩
    obtain ⟨c, t, ht, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hspan
    refine ⟨c, t, fun q hq => ht hq, ?_, he⟩
    have hh := congrArg mass he
    rw [mass_sum] at hh
    simp_rw [mass_smul] at hh
    have hterm : ∀ q ∈ t, c q * mass q = c q := by
      intro q hq
      rw [nonsingular_star_mass π hs q (ht hq), mul_one]
    rw [Finset.sum_congr rfl hterm, hmass] at hh
    exact hh

theorem signedNonsingularStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    SignedNonsingularStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  rw [signedNonsingularStarMixture_iff_span π hs, nonsingularStarSpan_eq,
    mem_starSpan_iff π hπ hs a ha]

theorem binary_signedNonsingularStarMixture_iff (p : Tensor ι Bool) :
    SignedNonsingularStarMixture uniformBinary p ↔ mass p = 1 ∧ FlipInvariant p := by
  rw [signedNonsingularStarMixture_iff_span uniformBinary
      (by norm_num [uniformBinary, Fintype.sum_bool]),
    nonsingularStarSpan_eq, binary_mem_starSpan_iff]

def nonsingularVariableStarSet : Set (Tensor ι κ) :=
  {p | ∃ π : κ → ℝ, (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧
    p ∈ nonsingularStarSet π}

def nonsingularVariableStarSpan : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (nonsingularVariableStarSet (ι := ι) (κ := κ))

theorem nonsingularVariableStarSpan_eq :
    nonsingularVariableStarSpan (ι := ι) (κ := κ) = variableStarSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨π, hπ, hs, M, hM, hdet, rfl⟩
    exact Submodule.subset_span ⟨π, hπ, hs, M, hM, rfl⟩
  · apply Submodule.span_le.mpr
    rintro p ⟨π, hπ, hs, hp⟩
    have hle : nonsingularStarSpan (ι := ι) π ≤ nonsingularVariableStarSpan := by
      apply Submodule.span_le.mpr
      intro q hq
      exact Submodule.subset_span ⟨π, hπ, hs, hq⟩
    apply hle
    rw [nonsingularStarSpan_eq]
    exact Submodule.subset_span hp

def SignedNonsingularVariableMixture (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ nonsingularVariableStarSet) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

theorem nonsingular_variable_mass (p : Tensor ι κ)
    (hp : p ∈ nonsingularVariableStarSet) : mass p = 1 := by
  obtain ⟨π, hπ, hs, hp⟩ := hp
  exact nonsingular_star_mass π hs p hp

theorem signedNonsingularVariableMixture_iff [Nonempty ι] [Nontrivial κ]
    (p : Tensor ι κ) :
    SignedNonsingularVariableMixture p ↔ mass p = 1 ∧ AcrossMarginals p := by
  classical
  have hspan (q : Tensor ι κ) : q ∈ nonsingularVariableStarSpan ↔ AcrossMarginals q := by
    rw [nonsingularVariableStarSpan_eq, mem_variableSpan_iff]
  constructor
  · rintro ⟨c, t, ht, hc, rfl⟩
    constructor
    · rw [mass_sum]
      simp_rw [mass_smul]
      calc
        (∑ q ∈ t, c q * mass q) = ∑ q ∈ t, c q :=
          Finset.sum_congr rfl (fun q hq => by
            rw [nonsingular_variable_mass q (ht q hq), mul_one])
        _ = 1 := hc
    · apply (hspan _).mp
      exact Submodule.sum_mem _ fun q hq =>
        Submodule.smul_mem _ _ (Submodule.subset_span (ht q hq))
  · rintro ⟨hmass, hp⟩
    obtain ⟨c, t, ht, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp ((hspan p).mpr hp)
    refine ⟨c, t, fun q hq => ht hq, ?_, he⟩
    have hh := congrArg mass he
    rw [mass_sum] at hh
    simp_rw [mass_smul] at hh
    have hterm : ∀ q ∈ t, c q * mass q = c q := by
      intro q hq
      rw [nonsingular_variable_mass q (ht hq), mul_one]
    rw [Finset.sum_congr rfl hterm, hmass] at hh
    exact hh

end SBDSpan
