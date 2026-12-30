module
public import ExcessFlow.Defs
@[expose] public noncomputable section
namespace ExcessFlow
open Finset

theorem escape {V A I : Type} [Fintype A] [DecidableEq I] (G : Network V A)
    (flag : V → Bool) (owner : V → I) (i : I) (x y : V) (f : A → ℝ)
    (u : UnitFlow G x y f) (ox : owner x = i) (hx : flag x = true)
    (hy : flag y = false) :
    1 ≤ leaks G owner i f +
      ∑ a, if owner (G.tail a) = i then
        (if flag (G.tail a) = true ∧ flag (G.head a) = false then G.cap a else 0)
      else 0 := by
  let p (v : V) : ℝ := if owner v = i ∧ flag v = true then 1 else 0
  have h := u.balance p
  rw [show p x = 1 by simp [p,ox,hx],show p y = 0 by simp [p,hy],sub_zero] at h
  unfold leaks
  rw [← h,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  obtain ⟨m,n⟩ := u.valid a
  have z := G.nn a
  by_cases t : owner (G.tail a) = i
  · cases ht : flag (G.tail a) <;> cases hh : flag (G.head a) <;>
      by_cases r : owner (G.head a) = i <;> simp [p,t,ht,hh,r] <;> linarith
  cases hh : flag (G.head a) <;> by_cases r : owner (G.head a) = i <;>
    simp [p,t,hh,r,m]

theorem charge {V A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (G : Network V A) (flag : V → Bool) (owner : V → I) (x y : I → V)
    (f : I → A → ℝ) (u : ∀ i, UnitFlow G (x i) (y i) (f i))
    (ox : ∀ i, owner (x i) = i) (hx : ∀ i, flag (x i) = true)
    (hy : ∀ i, flag (y i) = false)
    (limit : 2 * ∑ i, leaks G owner i (f i) ≤ (Fintype.card I : ℝ)) :
    (Fintype.card I : ℝ) ≤ 2 * boundary G flag := by
  have a := sum_le_sum (s := (univ : Finset I))
    (fun i _ => escape G flag owner i (x i) (y i) (f i) (u i) (ox i) (hx i) (hy i))
  rw [sum_add_distrib,sum_comm (s := (univ : Finset I)) (t := (univ : Finset A))] at a
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq,mem_univ,ite_true] at a
  unfold boundary
  linarith only [a,limit]

theorem leak_budget {I E : Type} [Fintype I] [Fintype E] (u : I → ℝ)
    (z : E → ℝ) (inc : I → E → ℝ)
    (out : ∀ i, u i ≤ ∑ e, inc i e)
    (ends : ∀ e, ∑ i, inc i e ≤ 2 * z e) (light : ∀ e, z e ≤ 1/4)
    (tree : Fintype.card E ≤ Fintype.card I) :
    2 * ∑ i, u i ≤ (Fintype.card I : ℝ) := by
  have a := sum_le_sum (s := univ) (fun i _ => out i)
  rw [sum_comm] at a
  have b := sum_le_sum (s := univ) (fun e _ =>
    (ends e).trans (show 2*z e ≤ 1/2 by linarith only [light e]))
  simp only [sum_const,card_univ,nsmul_eq_mul] at b
  have t : (Fintype.card E : ℝ) ≤ Fintype.card I := by exact_mod_cast tree
  linarith only [a,b,t]

theorem packed {V A I E : Type} [Fintype A] [Fintype I] [Fintype E] [DecidableEq I]
    (G : Network V A) (flag : V → Bool) (owner : V → I) (x y : I → V)
    (f : I → A → ℝ) (u : ∀ i, UnitFlow G (x i) (y i) (f i))
    (ox : ∀ i, owner (x i) = i) (hx : ∀ i, flag (x i) = true)
    (hy : ∀ i, flag (y i) = false)
    (z : E → ℝ) (inc : I → E → ℝ)
    (out : ∀ i, leaks G owner i (f i) ≤ ∑ e, inc i e)
    (ends : ∀ e, ∑ i, inc i e ≤ 2 * z e) (light : ∀ e, z e ≤ 1/4)
    (tree : Fintype.card E ≤ Fintype.card I) :
    (Fintype.card I : ℝ) ≤ 2 * boundary G flag := by
  exact charge G flag owner x y f u ox hx hy (leak_budget _ z inc out ends light tree)

end ExcessFlow
