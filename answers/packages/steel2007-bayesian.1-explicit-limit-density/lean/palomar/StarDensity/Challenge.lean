import Mathlib

namespace StarDensityChallenge
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

def scalarSum (g : ℝ ≃o ℝ) (a b c t : ℝ) : ℝ :=
  g.symm (t + a) + g.symm (t + b) + g.symm (t + c)

def lower (g : ℝ ≃o ℝ) (a b c : ℝ) : ℝ := g 0 - max a (max b c)
def upper (g : ℝ ≃o ℝ) (a b c : ℝ) : ℝ := g 0 - min a (min b c)

def prob1 (f₁ f₂ f₃ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f₁ x / (f₁ x + f₂ y + f₃ (-x-y))
def prob2 (f₁ f₂ f₃ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f₂ y / (f₁ x + f₂ y + f₃ (-x-y))

def j11 (A B C a c : ℝ) : ℝ :=
  (A*a*(A+B+C) - A*(A*a-C*c)) / (A+B+C)^2
def j12 (A B C b c : ℝ) : ℝ :=
  (-A*(B*b-C*c)) / (A+B+C)^2
def j21 (A B C a c : ℝ) : ℝ :=
  (-B*(A*a-C*c)) / (A+B+C)^2
def j22 (A B C b c : ℝ) : ℝ :=
  (B*b*(A+B+C) - B*(B*b-C*c)) / (A+B+C)^2

def jacobian (A B C a b c : ℝ) : ℝ :=
  j11 A B C a c * j22 A B C b c - j12 A B C b c * j21 A B C a c

def logOddsDet (a b c : ℝ) : ℝ := (a+c)*(b+c)-c*c

def densityExpression (p q r a b c gaussian : ℝ) : ℝ :=
  gaussian / (p*q*r*(a*b+a*c+b*c))

/-- Unnormalized half-line Gaussian Laplace kernel. Its common scale cancels. -/
def kernel (z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (z*u-u^2/2)
def kernelPrime (z : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (z*u-u^2/2)
def kernelLog (z : ℝ) : ℝ := Real.log (kernel z)
def kernelSlope (z : ℝ) : ℝ := kernelPrime z / kernel z

theorem scalar_root_existsUnique (g : ℝ ≃o ℝ) (a b c : ℝ) :
    ∃! t : ℝ, scalarSum g a b c t = 0 := by
  sorry

theorem scalar_root_bracket (g : ℝ ≃o ℝ) (a b c t : ℝ)
    (ht : scalarSum g a b c t = 0) :
    lower g a b c ≤ t ∧ t ≤ upper g a b c := by
  sorry

theorem decoded_normalization (g : ℝ ≃o ℝ) (p q r u v w t : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hs : p+q+r=1) :
    let A := u * Real.exp (g (g.symm (t + Real.log p - Real.log u)))
    let B := v * Real.exp (g (g.symm (t + Real.log q - Real.log v)))
    let C := w * Real.exp (g (g.symm (t + Real.log r - Real.log w)))
    A/(A+B+C)=p ∧ B/(A+B+C)=q ∧ C/(A+B+C)=r := by
  sorry

theorem equal_logodds_plane_unique (g : ℝ ≃o ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx : x₁+x₂+x₃=0) (hy : y₁+y₂+y₃=0)
    (h₁ : g x₁-g x₃=g y₁-g y₃) (h₂ : g x₂-g x₃=g y₂-g y₃) :
    x₁=y₁ ∧ x₂=y₂ ∧ x₃=y₃ := by
  sorry

theorem prob1_partial_x (f₁ f₂ f₃ : ℝ → ℝ) (x y a c : ℝ)
    (h₁ : HasDerivAt f₁ (f₁ x*a) x)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob1 f₁ f₂ f₃ t y)
      (j11 (f₁ x) (f₂ y) (f₃ (-x-y)) a c) x := by
  sorry

theorem prob1_partial_y (f₁ f₂ f₃ : ℝ → ℝ) (x y b c : ℝ)
    (h₂ : HasDerivAt f₂ (f₂ y*b) y)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob1 f₁ f₂ f₃ x t)
      (j12 (f₁ x) (f₂ y) (f₃ (-x-y)) b c) y := by
  sorry

theorem prob2_partial_x (f₁ f₂ f₃ : ℝ → ℝ) (x y a c : ℝ)
    (h₁ : HasDerivAt f₁ (f₁ x*a) x)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob2 f₁ f₂ f₃ t y)
      (j21 (f₁ x) (f₂ y) (f₃ (-x-y)) a c) x := by
  sorry

theorem prob2_partial_y (f₁ f₂ f₃ : ℝ → ℝ) (x y b c : ℝ)
    (h₂ : HasDerivAt f₂ (f₂ y*b) y)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob2 f₁ f₂ f₃ x t)
      (j22 (f₁ x) (f₂ y) (f₃ (-x-y)) b c) y := by
  sorry

theorem jacobian_identity (A B C a b c : ℝ) (hs : A+B+C ≠ 0) :
    jacobian A B C a b c = A*B*C*(a*b+a*c+b*c)/(A+B+C)^3 := by
  sorry

theorem jacobian_simplex (A B C a b c : ℝ) (hs : A+B+C ≠ 0) :
    jacobian A B C a b c =
      (A/(A+B+C))*(B/(A+B+C))*(C/(A+B+C))*(a*b+a*c+b*c) := by
  sorry

theorem jacobian_positive (A B C a b c : ℝ)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < jacobian A B C a b c := by
  sorry

theorem kernel_derivative_data (z : ℝ) :
    IntegrableOn (fun u : ℝ => u * Real.exp (z*u-u^2/2)) (Ioi 0) ∧
    HasDerivAt kernel (kernelPrime z) z := by
  sorry

theorem kernel_pos (z : ℝ) : 0 < kernel z := by
  sorry

theorem kernelPrime_pos (z : ℝ) : 0 < kernelPrime z := by
  sorry

theorem kernel_negative_bound (z : ℝ) (hz : z < 0) : kernel z ≤ -1/z := by
  sorry

theorem kernel_positive_bound (z : ℝ) (hz : 0 ≤ z) : Real.exp (z-2) ≤ kernel z := by
  sorry

theorem kernelLog_surjective : Function.Surjective kernelLog := by
  sorry

theorem actual_kernel_inverse :
    ∃ g : ℝ ≃o ℝ, (∀ z, g z = kernelLog z) ∧
      ∀ a b c : ℝ, ∃! t : ℝ, scalarSum g a b c t = 0 := by
  sorry

theorem actual_posterior_inverse_exists (p q r u v w : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hs : p+q+r=1) :
    ∃ x y z : ℝ, x+y+z=0 ∧
      (u*kernel x)/(u*kernel x+v*kernel y+w*kernel z)=p ∧
      (v*kernel y)/(u*kernel x+v*kernel y+w*kernel z)=q ∧
      (w*kernel z)/(u*kernel x+v*kernel y+w*kernel z)=r := by
  sorry

theorem actual_kernel_ratio_injective (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx : x₁+x₂+x₃=0) (hy : y₁+y₂+y₃=0)
    (h₁ : kernel x₁/kernel x₃=kernel y₁/kernel y₃)
    (h₂ : kernel x₂/kernel x₃=kernel y₂/kernel y₃) :
    x₁=y₁ ∧ x₂=y₂ ∧ x₃=y₃ := by
  sorry

theorem actual_kernel_jacobian_positive (x y u v w : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) :
    0 < jacobian (u*kernel x) (v*kernel y) (w*kernel (-x-y))
      (kernelSlope x) (kernelSlope y) (kernelSlope (-x-y)) := by
  sorry


end
end StarDensityChallenge
