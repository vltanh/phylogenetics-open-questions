import Mathlib

/-! Independent challenge: only the listed theorem proofs are holes.
The shared definitions are copied byte-for-byte from Defs.lean.
-/

-- BEGIN SHARED DEFINITIONS
namespace CherryCorrection

abbrev Spectrum (K : Type*) := Fin 4 → Fin 4 → K
abbrev Pattern := Fin 4 × Fin 4

section Ring
variable {K : Type*} [CommRing K]

def rowA (F : Spectrum K) (i : Fin 4) : K := F i 1 - F i 2
def rowB (c : K) (F : Spectrum K) (i : Fin 4) : K :=
  F i 0 - (c - 1) * F i 2 - c * F i 3
def colA (F : Spectrum K) (j : Fin 4) : K := F 1 j - F 2 j
def colB (c : K) (F : Spectrum K) (j : Fin 4) : K :=
  F 0 j - (c - 1) * F 2 j - c * F 3 j

def rowMinor (c : K) (F : Spectrum K) (i j : Fin 4) : K :=
  rowA F i * rowB c F j - rowB c F i * rowA F j
def colMinor (c : K) (F : Spectrum K) (i j : Fin 4) : K :=
  colA F i * colB c F j - colB c F i * colA F j

def residuals (c : K) (F : Spectrum K) : Fin 5 → K :=
  ![rowMinor c F 0 1, rowMinor c F 0 2,
    colMinor c F 0 1, colMinor c F 0 2, rowMinor c F 0 3]

def original (c : K) (F : Spectrum K) : Fin 4 → K :=
  ![rowMinor c F 0 1, rowMinor c F 0 2,
    colMinor c F 0 1, colMinor c F 0 2]

def flat (F : Spectrum K) : Fin 16 → K :=
  ![F 0 0, F 0 1, F 0 2, F 0 3, F 1 0, F 1 1, F 1 2, F 1 3,
    F 2 0, F 2 1, F 2 2, F 2 3, F 3 0, F 3 1, F 3 2, F 3 3]

/-- Literal transcription of the four polynomials printed on source p. 155. -/
def sourceQuadratics (c : K) (F : Spectrum K) : Fin 4 → K :=
  let f := flat F
  ![f 1*f 4-f 2*f 4-f 0*f 5+(c-1)*f 2*f 5+c*f 3*f 5+f 0*f 6
      -(c-1)*f 1*f 6-c*f 3*f 6-c*f 1*f 7+c*f 2*f 7,
    f 1*f 8-f 2*f 8-f 0*f 9+(c-1)*f 2*f 9+c*f 3*f 9+f 0*f 10
      -(c-1)*f 1*f 10-c*f 3*f 10-c*f 1*f 11+c*f 2*f 11,
    f 1*f 4-f 0*f 5-f 1*f 8+(c-1)*f 5*f 8+f 0*f 9
      -(c-1)*f 4*f 9+c*f 5*f 12-c*f 9*f 12-c*f 4*f 13+c*f 8*f 13,
    f 2*f 4-f 0*f 6-f 2*f 8+(c-1)*f 6*f 8+f 0*f 10
      -(c-1)*f 4*f 10+c*f 6*f 12-c*f 10*f 12-c*f 4*f 14+c*f 8*f 14]

def AllCherryMinors (c : K) (F : Spectrum K) : Prop :=
  (∀ i j, rowMinor c F i j = 0) ∧ (∀ i j, colMinor c F i j = 0)

def InChart (c : K) (F : Spectrum K) : Prop :=
  c ≠ 0 ∧ rowA F 0 ≠ 0 ∧ colA F 0 ≠ 0

def total (F : Spectrum K) : K := ∑ i, ∑ j, F i j
def frame (F : Spectrum K) : Fin 11 → K :=
  ![F 0 0, F 0 1, F 0 2, F 0 3, F 1 0, F 1 1, F 1 2,
    F 2 0, F 2 1, F 2 2, F 3 0]

def transition (c a : K) : Fin 2 → Fin 2 → K :=
  ![![1-a, a], ![c*a, 1-c*a]]

def pair (c a b : K) (s : Fin 2) : Fin 4 → K :=
  ![transition c a s 0 * transition c b s 0,
    transition c a s 0 * transition c b s 1,
    transition c a s 1 * transition c b s 0,
    transition c a s 1 * transition c b s 1]

/-- Two cherries joined through an arbitrary joint weight table on their parents. -/
def tensor (c a b d e : K) (H : Fin 2 → Fin 2 → K) : Spectrum K :=
  fun i j => H 0 0 * pair c a b 0 i * pair c d e 0 j +
    H 0 1 * pair c a b 0 i * pair c d e 1 j +
    H 1 0 * pair c a b 1 i * pair c d e 0 j +
    H 1 1 * pair c a b 1 i * pair c d e 1 j

def latent (c p a b : K) : Fin 2 → Fin 2 → K :=
  fun i j => p * transition c a 0 i * transition c b 0 j +
    (1-p) * transition c a 1 i * transition c b 1 j

/-- The source's balanced rooted tree, with the root sum explicitly factored. -/
def sourceModel (c p a b u v w z : K) : Spectrum K :=
  tensor c u v w z (latent c p a b)

def scaled (s : K) (F : Spectrum K) : Spectrum K := fun i j => s * F i j
def bump (F : Spectrum K) (v : Pattern) (t : K) : Spectrum K :=
  fun i j => F i j + if (i,j) = v then t else 0

def pivot : Fin 5 → Pattern := ![(1,3), (2,3), (3,1), (3,2), (3,3)]

/-- Rows are differentiation directions; columns are residuals. -/
def pivotJacobian (c : K) (F : Spectrum K) : Fin 5 → Fin 5 → K :=
  let A := rowA F 0
  let B := rowB c F 0
  let D := colA F 0
  ![![-c*A,0,0,0,0], ![0,-c*A,0,0,0], ![0,0,-c*D,0,-B],
    ![0,0,0,-c*D,B-(c-1)*A], ![0,0,0,0,-c*A]]

noncomputable def indeterminates : Spectrum (MvPolynomial Pattern K) := fun i j => MvPolynomial.X (i,j)
noncomputable def qPolynomial (c : K) : Fin 5 → MvPolynomial Pattern K :=
  residuals (MvPolynomial.C c) indeterminates
noncomputable def normalizationPolynomial : MvPolynomial Pattern K := total indeterminates - 1
def evalAt (F : Spectrum K) : MvPolynomial Pattern K →+* K :=
  MvPolynomial.eval (fun v => F v.1 v.2)

end Ring

section Field
variable {K : Type*} [Field K]

/-- Solve the five pivot entries, preserving the other eleven entries. -/
def complete (c : K) (F : Spectrum K) (y : Fin 5 → K) : Spectrum K :=
  let A := rowA F 0
  let B := rowB c F 0
  let D := colA F 0
  let E := colB c F 0
  let x8 := (A*(F 1 0-(c-1)*F 1 2)-B*(F 1 1-F 1 2)-y 0)/(c*A)
  let x12 := (A*(F 2 0-(c-1)*F 2 2)-B*(F 2 1-F 2 2)-y 1)/(c*A)
  let x14 := (D*(F 0 1-(c-1)*F 2 1)-E*(F 1 1-F 2 1)-y 2)/(c*D)
  let x15 := (D*(F 0 2-(c-1)*F 2 2)-E*(F 1 2-F 2 2)-y 3)/(c*D)
  let x16 := (A*(F 3 0-(c-1)*x15)-B*(x14-x15)-y 4)/(c*A)
  ![![F 0 0,F 0 1,F 0 2,F 0 3], ![F 1 0,F 1 1,F 1 2,x8],
    ![F 2 0,F 2 1,F 2 2,x12], ![F 3 0,x14,x15,x16]]

/-- A normalized algebraic section; it is not asserted to have nonnegative entries. -/
def sectionPoint (c : K) (y : Fin 5 → K) : Spectrum K :=
  let s := (-c^2-c*(y 0+y 1+y 3+y 4+2)-y 2)/(c*(c+1))
  ![![0,0,1,0], ![0,0,0,y 0/c], ![1,0,0,(y 1+1)/c],
    ![s,y 2/c,(y 3+1)/c,(y 4+s-(c-1)*y 2/c)/c]]

def normalizedBump (F : Spectrum K) (v : Pattern) (t : K) : Spectrum K :=
  scaled (1/(1+t)) (bump F v t)

end Field

def PositiveNormalized (F : Spectrum ℝ) : Prop :=
  (∀ i j, 0 < F i j) ∧ total F = 1

/-- A strictly interior source-model spectrum for every positive c. -/
noncomputable def witness (c : ℝ) : Spectrum ℝ :=
  let den := 16384*(c+1)^4
  ![![c*(16384*c^3+30153*c^2+18774*c+3969)/den,
      c*(3679*c^2+3210*c+567)/den,
      7*c*(5*c+3)*(137*c+63)/den,
      7*c*(699*c^2+1546*c+699)/den],
    ![c*(3679*c^2+3210*c+567)/den,
      c*(441*c^2+1558*c+81)/den,
      7*c*(27*c^2+202*c+27)/den,
      7*c*(3*c+5)*(63*c+137)/den],
    ![7*c*(5*c+3)*(137*c+63)/den,
      7*c*(27*c^2+202*c+27)/den,
      c*(81*c^2+1558*c+441)/den,
      c*(567*c^2+3210*c+3679)/den],
    ![7*c*(699*c^2+1546*c+699)/den,
      7*c*(3*c+5)*(63*c+137)/den,
      c*(567*c^2+3210*c+3679)/den,
      (3969*c^3+18774*c^2+30153*c+16384)/den]]

section Global
variable {K : Type*} [Field K]

/-- Coordinates in the order A, B, D, E, x, y, z, p, q, r, s, f1, f3, f9, f6, f16. -/
def cherryCoordinates (c : K) (F : Spectrum K) : Fin 16 → K :=
  ![rowA F 0, rowB c F 0, colA F 0, colB c F 0,
    rowA F 1, rowA F 2, colA F 1, rowB c F 1, rowB c F 2,
    colB c F 1, colB c F 2, F 0 0, F 0 2, F 2 0, F 1 1, F 3 3]

def fromCherryCoordinates (c : K) (u : Fin 16 → K) : Spectrum K :=
  let f₂ := u 12 + u 0
  let f₅ := u 13 + u 2
  let f₇ := u 14 - u 4
  let f₁₀ := u 14 - u 6
  let f₁₁ := f₁₀ - u 5
  ![![u 11, f₂, u 12, (u 11 - (c-1)*u 12 - u 1)/c],
    ![f₅, u 14, f₇, (f₅ - (c-1)*f₇ - u 7)/c],
    ![u 13, f₁₀, f₁₁, (u 13 - (c-1)*f₁₁ - u 8)/c],
    ![(u 11 - (c-1)*u 13 - u 3)/c,
      (f₂ - (c-1)*f₁₀ - u 9)/c, (u 12 - (c-1)*f₁₁ - u 10)/c, u 15]]

end Global

end CherryCorrection
-- END SHARED DEFINITIONS

namespace CherryCorrectionChallenge

open CherryCorrection

section RelationsField
variable {K : Type*} [Field K]

theorem global_coordinates (c : K) (hc : c ≠ 0) (u : Fin 16 → K) :
    cherryCoordinates c (fromCherryCoordinates c u) = u := by
  sorry

theorem global_spectrum (c : K) (hc : c ≠ 0) (F : Spectrum K) :
    fromCherryCoordinates c (cherryCoordinates c F) = F := by
  sorry

theorem global_quadratics (c : K) (F : Spectrum K) (u : Fin 16 → K)
    (hu : u = cherryCoordinates c F) :
    sourceQuadratics c F = ![u 0*u 7-u 1*u 4, u 0*u 8-u 1*u 5,
      u 2*u 9-u 3*u 6, u 2*u 10-u 3*(u 6-u 4+u 5)] := by
  sorry

theorem source_pivot_nonzero (c : K) :
    qPolynomial c 0 ≠ 0 := by
  sorry

theorem rational_relation_iff (Q₁ Q₂ Q₃ Q₄ a b d e : K) (h : Q₁ ≠ 0) :
    a*Q₁ + b*Q₂ + d*Q₃ + e*Q₄ = 0 ↔
    a = -(b*(Q₂/Q₁) + d*(Q₃/Q₁) + e*(Q₄/Q₁)) := by
  sorry

end RelationsField

section AlgebraRing
variable {K : Type*} [CommRing K]

theorem source_quadratics_eq (c : K) (F : Spectrum K) :
    sourceQuadratics c F = original c F := by
  sorry

theorem row_syzygy (c : K) (F : Spectrum K) (i j : Fin 4) :
    rowA F 0 * rowMinor c F i j =
      rowA F i * rowMinor c F 0 j - rowA F j * rowMinor c F 0 i := by
  sorry

theorem col_syzygy (c : K) (F : Spectrum K) (i j : Fin 4) :
    colA F 0 * colMinor c F i j =
      colA F i * colMinor c F 0 j - colA F j * colMinor c F 0 i := by
  sorry

theorem crossing_syzygy (c : K) (F : Spectrum K) :
    c * rowA F 0 * colMinor c F 0 3 =
      colB c F 0 * residuals c F 0 -
      (colB c F 0 - (c-1)*colA F 0) * residuals c F 1 -
      rowB c F 0 * residuals c F 2 +
      (rowB c F 0 - (c-1)*rowA F 0) * residuals c F 3 +
      c * colA F 0 * residuals c F 4 := by
  sorry

theorem tensor_cherry_invariants (c a b d e : K) (H : Fin 2 → Fin 2 → K) :
    AllCherryMinors c (tensor c a b d e H) := by
  sorry

theorem source_model_cherry_invariants (c p a b u v w z : K) :
    AllCherryMinors c (sourceModel c p a b u v w z) := by
  sorry

end AlgebraRing

section AlgebraDomain
variable {K : Type*} [CommRing K] [IsDomain K]

theorem five_equations_iff (c : K) (F : Spectrum K) (h : InChart c F) :
    AllCherryMinors c F ↔ ∀ k, residuals c F k = 0 := by
  sorry

end AlgebraDomain

section AlgebraField
variable {K : Type*} [Field K]

theorem completion_frame (c : K) (F : Spectrum K) (y : Fin 5 → K) :
    frame (complete c F y) = frame F := by
  sorry

theorem completion_residuals (c : K) (F : Spectrum K) (h : InChart c F)
    (y : Fin 5 → K) : residuals c (complete c F y) = y := by
  sorry

theorem completion_self (c : K) (F : Spectrum K) (h : InChart c F) :
    complete c F (residuals c F) = F := by
  sorry

theorem section_residuals (c : K) (hc : c ≠ 0) (hc1 : c+1 ≠ 0) (y : Fin 5 → K) :
    residuals c (sectionPoint c y) = y := by
  sorry

theorem section_normalized (c : K) (hc : c ≠ 0) (hc1 : c+1 ≠ 0)
    (y : Fin 5 → K) : total (sectionPoint c y) = 1 := by
  sorry

theorem no_polynomial_relation [Infinite K] (c : K) (hc : c ≠ 0)
    (hc1 : c+1 ≠ 0) (P : MvPolynomial (Fin 5) K)
    (hP : ∀ F : Spectrum K, total F = 1 → MvPolynomial.eval (residuals c F) P = 0) :
    P = 0 := by
  sorry

theorem normalized_bump_residuals (c t : K) (F : Spectrum K) (i j : Fin 5) :
    residuals c (normalizedBump F (pivot i) t) j =
      (1/(1+t))^2 * (residuals c F j + t * pivotJacobian c F i j) := by
  sorry

end AlgebraField

section MinimalityRing
variable {K : Type*} [CommRing K]

theorem eval_partial_qPolynomial (c : K) (F : Spectrum K) (i j : Fin 5) :
    evalAt F (MvPolynomial.pderiv (pivot i) (qPolynomial c j)) =
      pivotJacobian c F i j := by
  sorry

theorem residual_euler (c : K) (F : Spectrum K) (j : Fin 5) :
    (∑ a, ∑ b, F a b *
      evalAt F (MvPolynomial.pderiv (a,b) (qPolynomial c j))) =
      2 * residuals c F j := by
  sorry

end MinimalityRing

section MinimalityDomain
variable {K : Type*} [CommRing K] [IsDomain K]

theorem syzygy_coefficients_vanish (c : K) (F : Spectrum K) (hchart : InChart c F)
    (hzero : ∀ j, residuals c F j = 0)
    (g : Fin 5 → MvPolynomial Pattern K)
    (hrel : ∑ j, g j * qPolynomial c j = 0) :
    ∀ j, evalAt F (g j) = 0 := by
  sorry

theorem normalized_syzygy_coefficients_vanish (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0)
    (hnorm : total F = 1) (g : Fin 5 → MvPolynomial Pattern K)
    (H : MvPolynomial Pattern K)
    (hrel : ∑ j, g j * qPolynomial c j = H * normalizationPolynomial) :
    ∀ j, evalAt F (g j) = 0 := by
  sorry

theorem no_regular_elimination (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0) (k : Fin 5) :
    ¬ ∃ (H : MvPolynomial Pattern K) (g : Fin 5 → MvPolynomial Pattern K),
      evalAt F H ≠ 0 ∧ g k = 0 ∧
        H * qPolynomial c k = ∑ j, g j * qPolynomial c j := by
  sorry

theorem no_regular_elimination_normalized (c : K) (F : Spectrum K)
    (hchart : InChart c F) (hzero : ∀ j, residuals c F j = 0)
    (hnorm : total F = 1) (k : Fin 5) :
    ¬ ∃ (H T : MvPolynomial Pattern K) (g : Fin 5 → MvPolynomial Pattern K),
      evalAt F H ≠ 0 ∧ g k = 0 ∧
        H * qPolynomial c k = (∑ j, g j * qPolynomial c j) +
          T * normalizationPolynomial := by
  sorry

end MinimalityDomain

section WitnessReal


theorem witness_matches_model (c : ℝ) (hc : c+1 ≠ 0) :
    witness c = sourceModel c (c/(c+1))
      (1/(4*(c+1))) (1/(4*(c+1)))
      (1/(4*(c+1))) (1/(8*(c+1)))
      (1/(4*(c+1))) (1/(8*(c+1))) := by
  sorry

theorem witness_parameters (c : ℝ) (hc : 0 < c) :
    (0 < c/(c+1) ∧ c/(c+1) < 1) ∧
    (0 < 1/(4*(c+1)) ∧ 1/(4*(c+1)) < 1/(2*c)) ∧
    (0 < 1/(8*(c+1)) ∧ 1/(8*(c+1)) < 1/(2*c)) := by
  sorry

theorem witness_normalized (c : ℝ) (hc : 0 < c) : PositiveNormalized (witness c) := by
  sorry

theorem witness_anchors (c : ℝ) (hc : c+1 ≠ 0) :
    rowA (witness c) 0 = -9*c*(31*c+21)/(4096*(c+1)^3) ∧
    colA (witness c) 0 = -9*c*(31*c+21)/(4096*(c+1)^3) := by
  sorry

theorem witness_in_chart (c : ℝ) (hc : 0 < c) : InChart c (witness c) := by
  sorry

theorem witness_cherry_invariants (c : ℝ) (hc : 0 < c) :
    AllCherryMinors c (witness c) := by
  sorry

theorem normalized_bump_distance (F : Spectrum ℝ) (hF : PositiveNormalized F)
    (v : Pattern) (t : ℝ) (ht : 0 < t) (i j : Fin 4) :
    |normalizedBump F v t i j - F i j| < t := by
  sorry

theorem positive_counterexample_family (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    PositiveNormalized (normalizedBump (witness c) (3,3) t) ∧
    (∀ k, original c (normalizedBump (witness c) (3,3) t) k = 0) ∧
    residuals c (normalizedBump (witness c) (3,3) t) 4 ≠ 0 ∧
    (∀ i j, |normalizedBump (witness c) (3,3) t i j - witness c i j| < t) := by
  sorry

end WitnessReal

end CherryCorrectionChallenge
