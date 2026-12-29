module

public import DistanceSplit.LocusDefs
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace DistanceSplit

open MeasureTheory

/-- `lem:null` A polynomial nonzero at a point has finitely many zeros along each parametrized line from it. -/
theorem radial_finite {α : Type*} (p : MvPolynomial α ℝ) (a x : α → ℝ)
    (ha : MvPolynomial.eval a p ≠ 0) :
    Set.Finite {t : ℝ | MvPolynomial.eval (a + t • x) p = 0} := by
  let f := fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (x i)
  let q : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C f p
  have he (t : ℝ) : q.eval t = MvPolynomial.eval (a + t • x) p := by
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C f p) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hi : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
      ext r
      simp
    have hx : Polynomial.evalRingHom t ∘ f = a + t • x := by
      funext i
      simp [f,smul_eq_mul]
      exact mul_comm _ _
    rw [hi, hx, MvPolynomial.eval₂_id]
  have hn : q ≠ 0 := by
    intro hz
    have h := he 0
    simp [hz, ha.symm] at h
  exact (Polynomial.finite_setOfPred_isRoot hn).subset fun t ht => (he t).trans ht

/-- `lem:null` Nonzero real polynomials are nonvanishing on a dense set of full measure. -/
theorem regular_poly {α : Type*} [Fintype α] (p : MvPolynomial α ℝ) (hp : p ≠ 0) :
    Regular p := by
  obtain ⟨a,ha⟩ : ∃ a, MvPolynomial.eval a p ≠ 0 := by
    by_contra! hf
    exact hp (MvPolynomial.funext fun x => by rw [hf,map_zero])
  let D := α → ℝ
  let μ : Measure D := volume
  let ν : Measure ℝ := volume
  let Q := fun z : ℝ × D => MvPolynomial.eval (a + z.1 • z.2) p ≠ 0
  have hq : MeasurableSet {z | Q z} := by
    apply IsOpen.measurableSet
    exact isOpen_ne_fun (p.continuous_eval.comp
      (continuous_const.add (continuous_fst.smul continuous_snd))) continuous_const
  have h : ∀ᵐ z ∂μ.prod ν, Q (Prod.swap z) := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_swap hq)).mpr
    refine Filter.Eventually.of_forall fun x => ?_
    rw [ae_iff]
    simpa [Q] using (radial_finite p a x ha).measure_zero ν
  have h' : ∀ᵐ z ∂ν.prod μ, Q z := by
    rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hq]
    exact h
  have hn : ∀ᵐ t ∂ν, t ≠ 0 := by
    rw [ae_iff]
    simp [ν]
  obtain ⟨t,h₀,ht⟩ := (hn.and (Measure.ae_ae_of_ae_prod h')).exists
  have hi := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero h₀)).ae ht
  have hi' : ∀ᵐ x ∂μ, MvPolynomial.eval (a + x) p ≠ 0 := by
    simpa [Q,smul_inv_smul₀ h₀] using hi
  have H : ∀ᵐ x ∂μ, MvPolynomial.eval x p ≠ 0 := by
    rw [ae_iff, ← measure_preimage_add μ a]
    exact ae_iff.mp hi'
  exact ⟨H, μ.dense_of_ae H⟩

end DistanceSplit
