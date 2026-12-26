module
public import ParsimonyTies.Boundary
import Mathlib.Algebra.BigOperators.Fin
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem unitSign.mul {x y : ℝ} (a : unitSign x) (b : unitSign y) : unitSign (x*y) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> norm_num [unitSign]

theorem unitSign.diff {x y : ℝ} (a : unitSign x) (b : unitSign y) :
    x-y = 0 ∨ x-y = 2 ∨ x-y = -2 := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> norm_num

theorem unitSign.sign (b : Bool) : unitSign (ParsimonyTies.sign b) := by
  cases b <;> simp [ParsimonyTies.sign,unitSign]

theorem cross_values (x y : Pattern) :
    x.cross y = 0 ∨ x.cross y = 4 ∨ x.cross y = -4 := by
  have det : x.cross y =
      (sign x.a * sign y.e - sign y.a * sign x.e) *
      (sign x.c * sign y.d - sign x.d * sign y.c) := by
    unfold Pattern.cross
    ring
  rw [det]
  have u := ((unitSign.sign x.a).mul (unitSign.sign y.e)).diff
    ((unitSign.sign y.a).mul (unitSign.sign x.e))
  have v := ((unitSign.sign x.c).mul (unitSign.sign y.d)).diff
    ((unitSign.sign x.d).mul (unitSign.sign y.c))
  rcases u with a|a|a <;> rcases v with b|b|b <;> norm_num [a,b]

theorem discrete (O : Observations n r) (x : DataSet n r (k+3)) :
    O.contrast.test k x = 0 ∨ O.contrast.test k x = 4 ∨ O.contrast.test k x = -4 := by
  by_cases e : O.contrast.test k x = 0
  · exact .inl e
  obtain ⟨ne,piv,anc⟩ := O.test_support x e
  obtain ⟨u,v,hu,hv,_,_⟩ := O.decode _ _ ne
  have pivot : unitSign (O.contrast.pivot (x 2)) := by
    cases h : O.read (x 2) with
    | none => simp [Observations.contrast,Observations.entry,h] at piv
    | some w =>
      have hw : w.plain := by
        by_contra bad
        simp [Observations.contrast,Observations.entry,h,bad] at piv
      simpa only [Observations.contrast,Observations.entry,h,ite_eq_left hw]
        using (unitSign.sign w.a).mul (unitSign.sign w.c)
  have eq : O.contrast.test k x = u.cross v * O.contrast.pivot (x 2) := by
    have z (i : Fin k) : O.contrast.anchor (x i.succ.succ.succ) = 1 := ite_eq_left (anc i)
    simp only [Contrast.test,tensor,place,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Fin.succ_zero_eq_one,show ((1 : Fin (k+2)).succ : Fin (k+3)) = 2 by rfl,z,prod_const_one]
    simp only [Observations.contrast,Observations.entry,hu,hv,Pattern.cross]
    ring
  rw [eq]
  rcases cross_values u v with a|a|a <;> rcases pivot with b|b <;> norm_num [a,b]

theorem singleChoice (C : Finset (Graph n)) (f : DataSet n r k → Graph n)
    (ok : ∀ x, minimumScore C x (f x)) : deterministicMP C (chooseOne f) := by
  refine ⟨⟨?_,?_,?_⟩,fun x => ⟨f x,ok x,ite_eq_left rfl⟩⟩
  · intro x T
    unfold chooseOne
    split <;> norm_num
  · intro x T bad
    exact ite_eq_right (fun h : f x = T => bad (h ▸ (ok x).1))
  intro x
  simp [chooseOne,(ok x).1]

end ParsimonyTies
