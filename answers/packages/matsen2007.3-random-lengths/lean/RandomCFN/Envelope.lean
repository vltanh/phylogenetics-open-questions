module
public import RandomCFN.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomCFN
open Finset
open scoped Classical

theorem lower (t p q v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p*q = v^2) :
    env t v ≤ pair t p q := by
  have z : 2*v ≤ p+q := by
    by_contra! hh
    nlinarith [sq_nonneg (p-q)]
  unfold env pair
  rcases le_total 0 (2*v-t) with h1|h1
  · rw [max_eq_left h1]
    nlinarith [mul_nonneg (sub_nonneg.mpr z) h1, sq_nonneg (p+q-2*v)]
  · rw [max_eq_right h1]
    nlinarith [sq_nonneg (p+q-t)]

theorem projected (x y z D a b c d e : ℝ)
    (ha : unit a) (hb : unit b) (hc : unit c) (hd : unit d) (he : unit e) :
    ∃ v w, 0 ≤ v ∧ 0 ≤ w ∧ w ≤ v ∧
      relax x y z D v w ≤ full x y z D a b c d e := by
  obtain ⟨a0,_⟩ := ha
  obtain ⟨b0,_⟩ := hb
  obtain ⟨c0,_⟩ := hc
  obtain ⟨d0,_⟩ := hd
  obtain ⟨e0,e1⟩ := he
  let v := Real.sqrt (a*b*c*d)
  have hv : v^2 = a*b*c*d := Real.sq_sqrt (by positivity)
  have p : 0 ≤ v := Real.sqrt_nonneg _
  refine ⟨v,v*e,p,by positivity,mul_le_of_le_one_right p e1,?_⟩
  have l := lower x (a*b) (c*d) v (by positivity) (by positivity) (by rw [hv]; ring)
  have m := lower y (a*c*e) (b*d*e) (v*e) (by positivity) (by positivity)
    (by rw [mul_pow,hv]; ring)
  have n := lower z (a*d*e) (b*c*e) (v*e) (by positivity) (by positivity)
    (by rw [mul_pow,hv]; ring)
  unfold relax full
  rw [hv]
  exact add_le_add_left (add_le_add (add_le_add l m) n) _

theorem swap (x y v w : ℝ) (xy : y ≤ x) (vw : w ≤ v) :
    env x v + env y w ≤ env y v + env x w ∧
    (y < x → w < v → y < 2*v → env x v + env y w < env y v + env x w) := by
  let p := max (2*v-y) 0
  let q := max (2*w-y) 0
  let r := max (2*v-x) 0
  let s := max (2*w-x) 0
  have p0 : 0 ≤ p := le_max_right _ _
  have r0 : 0 ≤ r := le_max_right _ _
  have s0 : 0 ≤ s := le_max_right _ _
  have pq : q ≤ p := max_le_max (by linarith) le_rfl
  have rs : s ≤ r := max_le_max (by linarith) le_rfl
  have qs : s ≤ q := max_le_max (by linarith) le_rfl
  have aux : q-s ≤ p-r := by
    unfold p q r s
    simp only [max_def]
    split_ifs <;> linarith
  have bound := mul_le_mul aux (add_le_add pq rs) (by linarith : 0 ≤ q+s) (by linarith)
  unfold env
  change p - r ≥ q - s at aux
  unfold p q r s at bound
  refine ⟨by linarith, fun h j k => ?_⟩
  have pq' : q < p := max_lt (by unfold p; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
    (by unfold p; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have pr : r < p := max_lt (by unfold p; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
    (by unfold p; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have h1 := mul_le_mul_of_nonneg_right aux (by linarith : 0 ≤ q+s)
  have h2 := mul_lt_mul_of_pos_left (show q+s < p+r by linarith) (sub_pos.mpr pr)
  unfold p q r s at h1 h2
  linarith

end RandomCFN
