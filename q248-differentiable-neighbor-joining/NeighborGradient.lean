module
public import Trace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public noncomputable section
namespace NeighborGradient

open Finset DecoderFibres.NJ

variable {ι : Type*}

def boltz (β q : ℝ) := Real.exp (-β*q)
def normalizer (s : Finset ι) (β : ℝ) (q : ι→ℝ) := ∑ i∈s, boltz β (q i)
def prob (s : Finset ι) (β : ℝ) (q : ι→ℝ) (i : ι) := boltz β (q i)/normalizer s β q
def mix (s : Finset ι) (β : ℝ) (q v : ι→ℝ) := (∑ i∈s, boltz β (q i)*v i)/normalizer s β q

theorem norm_pos (s : Finset ι) (h : s.Nonempty) (β : ℝ) (q : ι→ℝ) : 0<normalizer s β q :=
  sum_pos (fun _ _ => Real.exp_pos _) h

theorem mix_eq (s : Finset ι) (β : ℝ) (q v : ι→ℝ) :
    mix s β q v = ∑ i∈s,prob s β q i*v i := by
  unfold mix prob
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _; ring

theorem prob_sum (s : Finset ι) (h : s.Nonempty) (β : ℝ) (q : ι→ℝ) :
    ∑ i∈s,prob s β q i = 1 := by
  unfold prob; rw [←sum_div]; exact div_self (norm_pos _ h _ _).ne'

theorem prob_pos (s : Finset ι) (h : s.Nonempty) (β : ℝ) (q : ι→ℝ) (i : ι) :
    0<prob s β q i := div_pos (Real.exp_pos _) (norm_pos _ h _ _)

/-- Directional derivative of a Gibbs expectation, including the change in
the selected cherry and the change in the score conditional on that cherry. -/
def tangent (s : Finset ι) (β : ℝ) (q v dq dv : ι→ℝ) :=
  mix s β q (fun i=>dv i-β*dq i*v i) + β*(mix s β q dq)*(mix s β q v)

theorem hasDerivAt_mix (s : Finset ι) (h : s.Nonempty) (β x : ℝ) (q v : ι→ℝ→ℝ)
    (dq dv : ι→ℝ) (hq : ∀ i∈s,HasDerivAt (q i) (dq i) x)
    (hv : ∀ i∈s,HasDerivAt (v i) (dv i) x) :
    HasDerivAt (fun t=>mix s β (fun i=>q i t) (fun i=>v i t))
      (tangent s β (fun i=>q i x) (fun i=>v i x) dq dv) x := by
  have db (i) (hi:i∈s) : HasDerivAt (fun t=>boltz β (q i t)) (boltz β (q i x)*(-β*dq i)) x :=
    ((hq i hi).const_mul (-β)).exp
  have dz := HasDerivAt.fun_sum (u:=s) (fun i hi=>db i hi)
  have dn := HasDerivAt.fun_sum (u:=s) (fun i hi=>(db i hi).mul (hv i hi))
  have pos := (norm_pos s h β fun i=>q i x).ne'
  have derivative := dn.div dz pos
  apply derivative.congr_deriv
  unfold tangent mix normalizer
  change ((∑ i∈s, (boltz β (q i x) * (-β*dq i) * v i x + boltz β (q i x)*dv i)) *
    (∑ i∈s, boltz β (q i x)) - (∑ i∈s, boltz β (q i x)*v i x) *
    (∑ i∈s, boltz β (q i x)*(-β*dq i)))/_ = _
  have e1 : (∑ i∈s, (boltz β (q i x)*(-β*dq i)*v i x+boltz β (q i x)*dv i)) =
      ∑ i∈s, boltz β (q i x)*(dv i-β*dq i*v i x) := sum_congr rfl (fun _ _=>by ring)
  have e2 : (∑ i∈s, boltz β (q i x)*(-β*dq i)) = -β*∑ i∈s, boltz β (q i x)*dq i := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _=>by ring)
  rw [e1,e2]
  change (∑ i∈s,boltz β (q i x))≠0 at pos
  field_simp; ring

end NeighborGradient
