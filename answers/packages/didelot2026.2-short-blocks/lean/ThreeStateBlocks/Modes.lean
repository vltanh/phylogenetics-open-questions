module

public import ThreeStateBlocks.Stats

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

lemma uniqueLinear (a b c d x y u v : K) (h : a*d-b*c ≠ 0)
    (e : a*x+b*y = a*u+b*v) (f : c*x+d*y = c*u+d*v) : x = u ∧ y = v := by
  constructor
  · apply mul_left_cancel₀ h
    linear_combination d * e - b * f
  · apply mul_left_cancel₀ h
    linear_combination a * f - c * e

lemma prony (z : Params K) :
    z.C 1 * z.C 3 - (z.C 2)^2 = z.A * z.B * z.alpha * z.beta * (z.alpha - z.beta)^2 := by
  unfold Params.C
  ring

lemma crossTriple (z : Params K) :
    z.T 2 2 - (z.alpha + z.beta) * z.T 1 2 + z.alpha * z.beta * z.T 1 1 =
      -(z.B * z.alpha * z.beta * (z.alpha - z.beta)^2) * z.c := by
  unfold Params.T
  ring

lemma recurrence (z : Params K) :
    z.C 2 * (z.alpha + z.beta) + (-z.C 1) * (z.alpha*z.beta) = z.C 3 ∧
    z.C 3 * (z.alpha + z.beta) + (-z.C 2) * (z.alpha*z.beta) = z.C 4 := by
  unfold Params.C
  constructor <;> ring

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma sortedUnique (x y u v : K) (h : x < y) (k : u < v)
    (s : x+y = u+v) (p : x*y = u*v) : x = u ∧ y = v := by
  have hf : (x-u)*(x-v) = 0 := by
    linear_combination x * s - p
  rcases mul_eq_zero.mp hf with hu|hv
  · exact ⟨sub_eq_zero.mp hu, by linarith⟩
  · exfalso
    linarith

lemma modeProduct (z : Params K) (h : z.separated) :
    z.B * z.alpha * z.beta * (z.alpha-z.beta)^2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (positive_B _ h).ne' h.2.1)
    (positive_beta _ h.1).ne') (pow_ne_zero _ (sub_ne_zero.mpr (sorted_modes _ h.1).ne))

/-- `lem:modes` Vanishing covariance determinant detects equality of the centre and satellite average. -/
theorem zeroContrast (z : Params K) (h : z.separated) :
    z.C 1 * z.C 3 - (z.C 2)^2 = 0 ↔ z.d = 0 := by
  rw [prony]
  have e : z.A * z.B * z.alpha * z.beta * (z.alpha-z.beta)^2 =
      z.A * (z.B * z.alpha * z.beta * (z.alpha-z.beta)^2) := by ring
  rw [e, mul_eq_zero, or_iff_left (modeProduct z h)]
  simp [Params.A, (positive_r z h.1).ne', (positive_s z h.1).ne']

/-- `lem:modes` The ordered roots, amplitudes and signed shift follow from the unbalanced moments. -/
theorem identifyModes (z y : Params K) (hz : z.separated) (hy : y.separated)
    (h : Same5 z y) (hd : z.d ≠ 0) :
    z.alpha = y.alpha ∧ z.beta = y.beta ∧ z.A = y.A ∧ z.B = y.B ∧ z.c = y.c := by
  have he : z.C 2 * (-z.C 2) - (-z.C 1) * z.C 3 ≠ 0 := by
    convert mt (zeroContrast z hz).mp hd using 1
    ring
  have e3 := (recurrence y).1
  have e4 := (recurrence y).2
  rw [← h.one, ← h.two, ← h.three] at e3
  rw [← h.two, ← h.three, ← h.four] at e4
  have hs := uniqueLinear _ _ _ _ _ _ _ _ he ((recurrence z).1.trans e3.symm)
    ((recurrence z).2.trans e4.symm)
  obtain ⟨ha,hb⟩ := sortedUnique _ _ _ _ (sorted_modes z hz.1) (sorted_modes y hy.1) hs.1 hs.2
  have en : z.alpha * z.beta^2 - z.beta * z.alpha^2 ≠ 0 := by
    have hh := mul_ne_zero (mul_ne_zero hz.2.1 (positive_beta _ hz.1).ne')
      (sub_ne_zero.mpr (sorted_modes _ hz.1).ne.symm)
    convert hh using 1
    ring
  have e1 := h.one
  have e2 := h.two
  simp only [Params.C, ← ha, ← hb, pow_one] at e1 e2
  have hab := uniqueLinear z.alpha z.beta (z.alpha^2) (z.beta^2) z.A z.B y.A y.B en
    (by linear_combination e1) (by linear_combination e2)
  refine ⟨ha,hb,hab.1,hab.2,?_⟩
  apply mul_left_cancel₀ (neg_ne_zero.mpr (modeProduct z hz))
  rw [← crossTriple z, ha, hb, hab.2, h.consecutive, h.spaced, h.double, crossTriple y]

end ThreeStateBlocks
