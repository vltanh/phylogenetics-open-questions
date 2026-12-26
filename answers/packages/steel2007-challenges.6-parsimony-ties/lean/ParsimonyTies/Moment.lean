module
public import ParsimonyTies.Transfer
import Mathlib.Algebra.BigOperators.Fin
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem independent (T : Graph n) (p : Parameters n) (w : Fin k → Observable n r) :
    expectation (tensor w) T p = ∏ i, moment T p (w i) := by
  unfold expectation tensor likelihood moment
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin k => Column n r)
    (fun i x => siteLaw T p x * w i x)).symm

theorem product_moment (T : Graph n) (p : Parameters n) (m : ℕ)
    (a b c d : Observable n r) :
    expectation (tensor (place m a b c d)) T p =
      moment T p a * (moment T p b * (moment T p c * moment T p d ^ m)) := by
  rw [independent]
  simp only [place,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,prod_const,
    card_univ,Fintype.card_fin]

namespace Contrast
variable (J : Contrast n r)

theorem identity (T : Graph n) (p : Parameters n) (m : ℕ) :
    expectation (J.test m) T p =
      2 * J.minor T p * moment T p J.pivot * moment T p J.anchor ^ m := by
  have eq : expectation (J.test m) T p =
      expectation (tensor (place m J.hc J.de J.pivot J.anchor)) T p +
      expectation (tensor (place m J.de J.hc J.pivot J.anchor)) T p -
      expectation (tensor (place m J.hd J.ce J.pivot J.anchor)) T p -
      expectation (tensor (place m J.ce J.hd J.pivot J.anchor)) T p := by
    simp only [expectation,test,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [eq,product_moment,product_moment,product_moment,product_moment]
  unfold minor
  ring

end Contrast
end ParsimonyTies
