import ATRSpan.Modes

/-! Nonsingular-domain bridge.  This is an exact algebraic argument: no
closure convention, limiting probability model, or determinant hypothesis is
silently added to the original spanning witnesses. -/
noncomputable section
open scoped BigOperators
namespace ATRSpan

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]

def regularize (M : Kernel κ) (t : ℝ) : Kernel κ := (1-t) • M + t • (1 : Kernel κ)

theorem regularize_apply (M : Kernel κ) (t : ℝ) (a b : κ) :
    regularize M t a b = (1-t) * M a b + t * (if a = b then 1 else 0) := by
  simp [regularize, Matrix.one_apply]

@[simp] theorem regularize_zero (M : Kernel κ) : regularize M 0 = M := by simp [regularize]
@[simp] theorem regularize_one (M : Kernel κ) : regularize M 1 = 1 := by simp [regularize]

theorem regularize_good (π : κ → ℝ) (T : Shape) (M : Shape.Edge T → Kernel κ)
    (hM : GoodTreeKernels π T M) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    GoodTreeKernels π T (fun e => regularize (M e) t) := by
  rcases hM with ⟨hpos,hsto,hsta,hrev,hcom⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e a b
    rw [regularize_apply]
    have hleft : 0 < (1-t) * M e a b := mul_pos (sub_pos.mpr ht.2) (hpos e a b)
    have hright : 0 ≤ t * (if a = b then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    linarith
  · intro e a
    simp_rw [regularize_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsto e a, mul_one]
    simp [Finset.mul_sum, mul_ite]
  · intro e b
    simp_rw [regularize_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have hleft : (∑ a, π a * ((1-t) * M e a b)) = (1-t) * π b := by
      rw [← hsta e b, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hleft]
    have hright : (∑ a, π a * (t * (if a = b then (1 : ℝ) else 0))) = t * π b := by
      simp [mul_ite, ite_mul, mul_comm]
    rw [hright]
    ring
  · intro e a b
    rw [regularize_apply, regularize_apply]
    by_cases hab : a = b
    · subst b
      rfl
    · simp only [hab, Ne.symm hab, if_false, mul_zero, add_zero]
      calc
        _ = (1-t) * (π a * M e a b) := by ring
        _ = (1-t) * (π b * M e b a) := by rw [hrev e a b]
        _ = _ := by ring
  · intro e d
    change Commute (regularize (M e) t) (regularize (M d) t)
    unfold regularize
    apply Commute.add_left
    · apply Commute.add_right
      · exact ((show Commute (M e) (M d) from hcom e d).smul_left (1-t)).smul_right (1-t)
      · exact ((Commute.one_right (M e)).smul_left (1-t)).smul_right t
    · apply Commute.add_right
      · exact ((Commute.one_left (M d)).smul_left t).smul_right (1-t)
      · exact ((Commute.refl (1 : Kernel κ)).smul_left t).smul_right t

def kernelPolynomial (M : Kernel κ) : Matrix κ κ ℝ[X] :=
  fun a b => (1-Polynomial.X) * Polynomial.C (M a b) +
    Polynomial.X * Polynomial.C ((1 : Kernel κ) a b)

theorem eval_kernelPolynomial (M : Kernel κ) (t : ℝ) (a b : κ) :
    (kernelPolynomial M a b).eval t = regularize M t a b := by
  simp [kernelPolynomial, regularize, Matrix.one_apply]

def determinantPolynomial (T : Shape) (M : Shape.Edge T → Kernel κ) : ℝ[X] :=
  ∏ e, (kernelPolynomial (M e)).det

theorem eval_kernelPolynomial_det (M : Kernel κ) (t : ℝ) :
    (kernelPolynomial M).det.eval t = (regularize M t).det := by
  change (Polynomial.evalRingHom t) (kernelPolynomial M).det = _
  rw [RingHom.map_det]
  congr 1
  ext a b
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
    using eval_kernelPolynomial M t a b

theorem eval_determinantPolynomial (T : Shape) (M : Shape.Edge T → Kernel κ) (t : ℝ) :
    (determinantPolynomial T M).eval t = ∏ e, (regularize (M e) t).det := by
  simp [determinantPolynomial, Polynomial.eval_prod, eval_kernelPolynomial_det]

theorem determinantPolynomial_ne_zero (T : Shape) (M : Shape.Edge T → Kernel κ) :
    determinantPolynomial T M ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (1 : ℝ)) h
  simpa [eval_determinantPolynomial] using he

/-- The actual latent-state formula, now with one polynomial parameter shared by all edges. -/
def lawPolynomial (π : κ → ℝ) (T : Shape) (M : Shape.Edge T → Kernel κ)
    (x : Shape.Leaf T → κ) : ℝ[X] :=
  ∑ z : Shape.Vertex T → κ,
    Polynomial.C (π (z (Shape.root T)) * observationMask T z x) *
      ∏ e, kernelPolynomial (M e) (z (Shape.source T e)) (z (Shape.target T e))

theorem eval_lawPolynomial (π : κ → ℝ) (T : Shape) (M : Shape.Edge T → Kernel κ)
    (t : ℝ) (x : Shape.Leaf T → κ) :
    (lawPolynomial π T M x).eval t = treeLaw π T (fun e => regularize (M e) t) x := by
  simp [lawPolynomial, treeLaw, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    eval_kernelPolynomial]

section PolynomialCurves
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def scalarPolynomial (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (p : Ω → ℝ[X]) : ℝ[X] :=
  ∑ x, Polynomial.C (L (fun y => if x = y then 1 else 0)) * p x

theorem eval_scalarPolynomial (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (p : Ω → ℝ[X]) (t : ℝ) :
    (scalarPolynomial L p).eval t = L (fun x => (p x).eval t) := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [scalarPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- An infinite set of values determines the span of a finite polynomial curve. -/
theorem polynomialCurve_mem (P : Submodule ℝ (Ω → ℝ)) (p : Ω → ℝ[X])
    (S : Set ℝ) (hS : S.Infinite)
    (hmem : ∀ t ∈ S, (fun x => (p x).eval t) ∈ P) (t₀ : ℝ) :
    (fun x => (p x).eval t₀) ∈ P := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P _).mp
  intro L hL
  have hzero : scalarPolynomial L p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hS.mono
    intro t ht
    change (scalarPolynomial L p).eval t = 0
    rw [eval_scalarPolynomial]
    exact (Submodule.mem_dualAnnihilator L).mp hL _ (hmem t ht)
  rw [← eval_scalarPolynomial, hzero]
  simp
end PolynomialCurves

def nonsingularTreeSet (π : κ → ℝ) (T : Shape) : Set (TreeTensor T κ) :=
  {p | ∃ M, GoodTreeKernels π T M ∧ (∀ e, (M e).det ≠ 0) ∧ p = treeLaw π T M}

def nonsingularTreeSpan (π : κ → ℝ) (T : Shape) : Submodule ℝ (TreeTensor T κ) :=
  Submodule.span ℝ (nonsingularTreeSet π T)

/-- Removing every singular parameter point leaves the tree-model span unchanged. -/
theorem treeLaw_mem_nonsingularTreeSpan (π : κ → ℝ) (T : Shape)
    (M : Shape.Edge T → Kernel κ) (hM : GoodTreeKernels π T M) :
    treeLaw π T M ∈ nonsingularTreeSpan π T := by
  let D := determinantPolynomial T M
  let S : Set ℝ := Set.Ioo 0 1 \ {t | D.IsRoot t}
  have hS : S.Infinite :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).sdiff
      (Polynomial.finite_setOfPred_isRoot (determinantPolynomial_ne_zero T M))
  have hmem : ∀ t ∈ S, (fun x => (lawPolynomial π T M x).eval t) ∈
      nonsingularTreeSpan π T := by
    intro t ht
    have hgood := regularize_good π T M hM t ht.1
    have hprod : (∏ e, (regularize (M e) t).det) ≠ 0 := by
      simpa only [D, Polynomial.IsRoot, eval_determinantPolynomial] using ht.2
    have hnonsing (e : Shape.Edge T) : (regularize (M e) t).det ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod) e (Finset.mem_univ e)
    apply Submodule.subset_span
    refine ⟨_, hgood, hnonsing, ?_⟩
    funext x
    exact eval_lawPolynomial π T M t x
  have h := polynomialCurve_mem (nonsingularTreeSpan π T) (lawPolynomial π T M) S hS hmem 0
  simpa only [eval_lawPolynomial, regularize_zero] using h

def nonsingularPhyloSet [Fintype ι] [DecidableEq ι] (π : κ → ℝ) : Set ((ι → κ) → ℝ) :=
  {p | ∃ (T : Shape) (labels : Shape.Leaf T ≃ ι) (M : Shape.Edge T → Kernel κ),
    GoodTreeKernels π T M ∧ (∀ e, (M e).det ≠ 0) ∧
      p = fun x => treeLaw π T M (x ∘ labels)}

def nonsingularPhyloSpan [Fintype ι] [DecidableEq ι] (π : κ → ℝ) :
    Submodule ℝ ((ι → κ) → ℝ) := Submodule.span ℝ (nonsingularPhyloSet π)

theorem nonsingularPhyloSpan_eq [Fintype ι] [DecidableEq ι] (π : κ → ℝ) :
    nonsingularPhyloSpan (ι := ι) π = phyloSpan π := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨T, labels, M, hM, hdet, rfl⟩
    exact Submodule.subset_span ⟨T, labels, M, hM, rfl⟩
  · apply Submodule.span_le.mpr
    rintro p ⟨T, labels, M, hM, rfl⟩
    have hmap : nonsingularTreeSpan π T ≤
        (nonsingularPhyloSpan π).comap (relabelTensor T labels) := by
      apply Submodule.span_le.mpr
      rintro q ⟨N, hN, hdet, rfl⟩
      exact Submodule.subset_span ⟨T, labels, N, hN, hdet, rfl⟩
    exact hmap (treeLaw_mem_nonsingularTreeSpan π T M hM)

end ATRSpan
