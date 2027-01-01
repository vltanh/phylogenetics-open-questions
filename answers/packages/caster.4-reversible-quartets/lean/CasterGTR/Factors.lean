module

public import CasterGTR.Internal
public import CasterGTR.Distinguished

/-! # Conditional means before the outgroup joins -/

@[expose] public noncomputable section

open Finset Wastral
open Real (exp exp_add exp_pos)

namespace CasterGTR.History

variable {ι : Type*}

def slope (f : ι → ℝ) (m : Modes ι) (v : Leaves → ℝ) :=
  ∑ i, f (m i) * v i

def outside (f : ι → ℝ) (m : Modes ι) (o : Leaves) (v : Leaves → ℝ) (T : ℝ) :=
  exp (-(f (m o)*v o)*T)

theorem pendant_tips (f : ι → ℝ) (m : Modes ι) (o : Leaves) (v : Leaves → ℝ) (τ T : ℝ) :
    pendant f m (tips o v τ T) = outside f m o v T * exp (-slope f m v * τ) := by
  simp only [pendant, tips, shift, mul_add, mul_ite, mul_zero, neg_add,
    neg_ite, neg_zero, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
    outside, slope, neg_mul, sum_mul, sum_neg_distrib, ← exp_add, mul_assoc]
  congr 1
  ring

theorem pendant_shift (f : ι → ℝ) (m : Modes ι) (s : Leaves → ℝ) (i : Leaves)
    (x : ℝ) : pendant f m (shift s i x) =
      pendant f m s * exp (-f (m i)*x) := by
  simp [pendant, shift, mul_add, mul_ite, sum_add_distrib, exp_add, mul_comm]

theorem pendant_ingroup (f : ι → ℝ) (m : Modes ι) (s : Leaves → ℝ) (o : Leaves)
    (x : ℝ) : pendant f m (ingroup s o x) = pendant f m s * exp (-ingRate f m o * x) := by
  simp only [ingroup, pendant, ingRate, mul_add, neg_add, sum_add_distrib,
    ← exp_add, neg_mul, sum_mul, sum_neg_distrib]
  congr 1
  congr 2
  exact sum_congr rfl fun i _ => by split <;> simp

variable (f : ι → ℝ) (m : Modes ι) (k : Fin 3 → ℝ) (h : ι)

theorem component_attach (g : Raw) (s : Leaves → ℝ) (x : ℝ) :
    component f m k h (attach g s x) =
      pendant f m s * exp (-f h * x) * component f m k h g := by
  simp only [component, attach, pendant, Pi.add_apply, mul_add, neg_add,
    sum_add_distrib, exp_add]
  ring

def eFour (o : Leaves) (r : ℝ) (ω : Sources) :=
  component f m k h (lastFour o r ω)

def eThree (o : Leaves) (r : ℝ) (q : Fin 3) (ω : Sources) :=
  component f m k h (lastThree q o (mate o q) r ω)

def eTwo (f : ι → ℝ) (m : Modes ι) (o : Leaves) (r : ℝ) (ω : Sources) :=
  exp (-f (m o)*(2*r*ω.clock 2 0))

theorem finish_component (o : Leaves) (q : Fin 3) (s : Leaves → ℝ)
    (r t v : ℝ) (ω : Sources) :
    component f m k h (finish o q s 0 r t v ω) =
    pendant f m s * (if v < t then
      k q * eTwo f m o r ω * exp (-(r*midRate f m o (q,h))*v) * exp (-(r*f (m o))*(t-v))
    else eThree f m k h o r q ω * exp (-(r*midRate f m o (q,h))*t)) := by
  unfold finish
  dsimp only
  by_cases hv : v < t
  · simp only [hv, ↓reduceIte, component, zero_add, pendant_shift, eTwo, midRate]
    rw [show -f (m o) * (r*(t-v)+2*r*ω.clock 2 0) =
        -f (m o)*(2*r*ω.clock 2 0) + -(r*f (m o))*(t-v) by ring, exp_add,
      show -(r*(f (m (mate o q))+f h))*v =
        -f (m (mate o q))*(r*v) + -f h*(r*v) by ring, exp_add]
    ring
  · simp only [hv, ↓reduceIte, component_attach, zero_add, pendant_shift, midRate, eThree]
    rw [show -(r*(f (m (mate o q)) + f h))*t =
      -f (m (mate o q))*(r*t) + -f h*(r*t) by ring, exp_add]
    ring

/-- A clock started with three lineages. Its coefficients retain all randomness
above the root and none of the waiting times below it. -/
def term (l j w T u v z₀ z₁ z₂ : ℝ) : ℝ :=
  if u < T then exp (-l*u) * (if v < T-u then
    z₂ * exp (-j*v) * exp (-w*(T-u-v))
    else z₁ * exp (-j*(T-u)))
  else z₀ * exp (-l*T)

theorem boundary_component (o : Leaves) (s : Leaves → ℝ) (r T u v : ℝ)
    (q : Fin 3) (ω : Sources) :
    component f m k h (boundary o s r T (u,v,q,ω)) =
      pendant f m s * term (r*ingRate f m o) (r*midRate f m o (q,h))
        (r*f (m o)) T u v (eFour f m k h o r ω) (eThree f m k h o r q ω)
        (k q * eTwo f m o r ω) := by
  unfold boundary term
  dsimp only
  by_cases hu : u < T
  · simp only [hu, ↓reduceIte, finish_component, pendant_ingroup]
    rw [show -ingRate f m o * (r*u) = -(r*ingRate f m o)*u by ring, mul_assoc]
  · simp only [hu, ↓reduceIte, component_attach, pendant_ingroup, eFour, mul_zero, Real.exp_zero]
    rw [show -ingRate f m o * (r*T) = -(r*ingRate f m o)*T by ring]
    ring

end CasterGTR.History
