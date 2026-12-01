import Multilocus.Finite

namespace Multilocus

open scoped Classical

open scoped BigOperators
open MeasureTheory

variable {G A : Type*} [MeasurableSpace G] [Fintype A]

/-- Sum all sites but the first *after* integrating over the shared latent genealogy. -/
theorem integrated_first_site (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) (a : A) :
    (∑ y : Fin m → A, locusProb μ k m (a,y)) = ∫ g, (k g).mass a ∂μ := by
  unfold locusProb
  rw [← integral_finsetSum Finset.univ (fun y _ => conditional_integrable μ k hm m (a,y))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun g => conditional_marginal (k g) m a)

theorem push_fst_mass {B : Type*} [Fintype B] (p : Law (A × B)) (a : A) :
    (pushLaw p Prod.fst).mass a = ∑ b, p.mass (a,b) := by
  classical
  change (∑ x ∈ Finset.univ.filter (fun x : A × B => x.1 = a), p.mass x) = _
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem siteLaw_mass (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (a : A) : (siteLaw μ k hm).mass a = ∫ g, (k g).mass a ∂μ := by
  unfold siteLaw
  rw [push_fst_mass]
  exact integrated_first_site μ k hm 0 a

theorem integrated_push_first (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) : pushLaw (integratedLaw μ k hm m) Prod.fst = siteLaw μ k hm := by
  apply Law.ext
  funext a
  rw [push_fst_mass, siteLaw_mass]
  exact integrated_first_site μ k hm m a

end Multilocus
