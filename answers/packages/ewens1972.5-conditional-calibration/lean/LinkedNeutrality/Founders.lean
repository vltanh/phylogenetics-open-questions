module
public import LinkedNeutrality.Complete
public import LinkedNeutrality.Cells
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

theorem linked_complete (m : X → Bool × Bool → ℕ) (n : ℕ) (c f : X → ℝ) (α u r : ℝ)
    (hu : u < 1/2) (hr : r < 1) (inj : Function.Injective m)
    (degree : ∀ x, ∑ i, m x i = n) (hc : ∀ x, 0 < c x)
    (exactSize : ∀ s t d : ℝ, (∀ i j, 0 < cell s t d i j) →
      let p := fun i : Bool × Bool => linked s t d u r i.1 i.2
      mean (countsLaw m c p) f = α * total (countsLaw m c p)) :
    ∀ x, f x = α := by
  let v := fun _ : Bool × Bool => (1:ℝ)
  let S := fun z : Bool × Bool → ℝ => normalized z (true,true) + normalized z (true,false)
  let T := fun z : Bool × Bool → ℝ => normalized z (true,true) + normalized z (false,true)
  let A := fun z => (S z-u)/(1-2*u)
  let C := fun z => (T z-u)/(1-2*u)
  let E := fun z => (normalized z (true,true) - S z*T z)/((1-r)*(1-2*u)^2)
  have tv : total v = 4 := by norm_num [v, total, Fintype.sum_prod_type]
  have h0 : total v ≠ 0 := by rw [tv]; norm_num
  have hn (i : Bool × Bool) : ContinuousAt (fun z : Bool × Bool → ℝ => normalized z i) v :=
    (continuous_apply i).continuousAt.div (continuous_finsetSum _ (fun i _ => continuous_apply i)).continuousAt h0
  have hA : A v = 1/2 := by
    simp only [A,S,normalized,tv,v]
    rw [div_eq_iff (by linarith : (1:ℝ)-2*u ≠ 0)]
    ring
  have hC : C v = 1/2 := by
    simp only [C,T,normalized,tv,v]
    rw [div_eq_iff (by linarith : (1:ℝ)-2*u ≠ 0)]
    ring
  have hE : E v = 0 := by norm_num [E, S,T,normalized,tv,v]
  have evt : ∀ᶠ z in nhds v, ∀ i j, 0 < cell (A z) (C z) (E z) i j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have cont : ContinuousAt (fun z => cell (A z) (C z) (E z) i j) v := by
      cases i <;> cases j <;> simp [cell,A,C,E,S,T] <;> fun_prop
    apply continuousAt_const.eventually_lt cont
    rw [hA,hC,hE]
    cases i <;> cases j <;> norm_num [cell]
  obtain ⟨ε, he, ball⟩ := Metric.eventually_nhds_iff.mp evt
  apply complete_counts m n c f α (fun _ => 1) (fun _ => 1+ε) inj degree hc
    (fun _ => ⟨zero_le_one, by linarith⟩)
  intro z hz
  have near : dist z v < ε := by
    rw [dist_pi_lt_iff he]
    intro j
    rw [Real.dist_eq, abs_lt]
    change -ε < z j - 1 ∧ z j - 1 < ε
    obtain ⟨hx, hy⟩ := hz j
    constructor <;> linarith
  have pos : 0 < total z := sum_pos (fun i _ => zero_lt_one.trans (hz i).1) univ_nonempty
  have law : total (normalized z) = 1 := by
    simp only [total,normalized,← sum_div]
    exact div_self pos.ne'
  have eq : (fun i : Bool × Bool => linked (A z) (C z) (E z) u r i.1 i.2) = normalized z := by
    funext i
    exact recover _ law u r hu hr i.1 i.2
  have result := exactSize (A z) (C z) (E z) (ball near)
  dsimp only at result
  rwa [eq] at result

end LinkedNeutrality
