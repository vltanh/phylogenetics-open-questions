import Mathlib

noncomputable section

/-! Exact finite design model. The normal-CDF numerical adapter is not part of these definitions. -/
namespace ScaleDesign

@[ext] structure Sym2 where
  a : ℝ
  b : ℝ
  d : ℝ

def det (M : Sym2) : ℝ := M.a * M.d - M.b ^ 2
def quad (M : Sym2) (x y : ℝ) : ℝ := M.a*x^2 + 2*M.b*x*y + M.d*y^2
def PD (M : Sym2) : Prop := ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < quad M x y
def PSD (M : Sym2) : Prop := ∀ x y : ℝ, 0 ≤ quad M x y
def value (M : Sym2) : ℝ := (M.a + M.d + 2*M.b) / det M
def zx (M : Sym2) : ℝ := (M.d + M.b) / det M
def zy (M : Sym2) : ℝ := -(M.a + M.b) / det M
def solves (M : Sym2) (x y : ℝ) : Prop :=
  M.a*x + M.b*y = 1 ∧ M.b*x + M.d*y = -1
def affine (M H : Sym2) (t : ℝ) : Sym2 :=
  ⟨M.a+t*H.a, M.b+t*H.b, M.d+t*H.d⟩
def info {ι : Type*} [Fintype ι] (M : Sym2) (u v w : ι → ℝ) : Sym2 :=
  ⟨M.a + ∑ i, w i*(u i)^2,
   M.b + ∑ i, w i*u i*v i,
   M.d + ∑ i, w i*(v i)^2⟩
def pairInfo (M : Sym2) (u₁ v₁ u₂ v₂ α β : ℝ) : Sym2 :=
  ⟨M.a+α*u₁^2+β*u₂^2, M.b+α*u₁*v₁+β*u₂*v₂, M.d+α*v₁^2+β*v₂^2⟩
def score (u v x y : ℝ) : ℝ := (u*x+v*y)^2
def Certificate {ι : Type*} [Fintype ι]
    (M : Sym2) (u v w : ι → ℝ) (x y rate : ℝ) : Prop :=
  solves (info M u v w) x y ∧
  (∀ i, score (u i) (v i) x y ≤ rate) ∧
  (∀ i, 0 < w i → score (u i) (v i) x y = rate)

end ScaleDesign
