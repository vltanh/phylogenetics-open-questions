import Mathlib

noncomputable section

set_option autoImplicit false

namespace EuclideanRepulsion

structure Edges where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def Legal (t : Edges) : Prop :=
  0 ≤ t.a ∧ t.a ≤ 1 ∧ 0 ≤ t.b ∧ t.b ≤ 1 ∧
  0 ≤ t.c ∧ t.c ≤ 1 ∧ 0 ≤ t.d ∧ t.d ≤ 1 ∧ 0 ≤ t.e ∧ t.e ≤ 1

def pairLoss (x p q : ℝ) : ℝ := (p - x)^2 + (q - x)^2

def loss (x y z D : ℝ) (t : Edges) : ℝ :=
  pairLoss x (t.a*t.b) (t.c*t.d) +
  pairLoss y (t.a*t.c*t.e) (t.b*t.d*t.e) +
  pairLoss z (t.a*t.d*t.e) (t.b*t.c*t.e) +
  (t.a*t.b*t.c*t.d - D)^2

def uniformLoss (x y z D v w : ℝ) : ℝ :=
  2*(v-x)^2 + 2*(w-y)^2 + 2*(w-z)^2 + (v^2-D)^2

def cubic (D v : ℝ) : ℝ := v^3 + (1-D)*v

def gap (D x y v w : ℝ) : ℝ :=
  min (2*(x-y)*(v-w)) (2*(1-D)*(v-w)^2/(2*(1-D)+4))

def uniformEdges (v w : ℝ) : Edges :=
  ⟨Real.sqrt v, Real.sqrt v, Real.sqrt v, Real.sqrt v, w/v⟩

def A (r s : ℝ) : ℝ := r*s
def B (r s u : ℝ) : ℝ := u*(r^2+s^2)/2
def C (r s u : ℝ) : ℝ := u*r*s

def Source (r s u : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ 0 < s ∧ s < 1 ∧ 0 < u ∧ u < 1

def Moderate (r s : ℝ) : Prop := r^2+s^2 < 3*r*s

def Certified (x y z D v w : ℝ) : Prop :=
  0 < v ∧ v < 1 ∧ 0 < w ∧ w < v ∧
  cubic D v = x ∧ w = (y+z)/2 ∧
  (∀ t, Legal t → uniformLoss x y z D v w ≤ loss x y z D t) ∧
  (y < x → ∀ t, Legal t → uniformLoss x y z D v w < loss y x z D t) ∧
  (z < x → ∀ t, Legal t → uniformLoss x y z D v w < loss z x y D t)

def spin (b : Bool) : ℝ := if b then -1 else 1
def transition (f : ℝ) (b c : Bool) : ℝ := (1 + f*spin b*spin c)/2

def siteProb (t : Edges) (b₁ b₂ b₃ b₄ : Bool) : ℝ :=
  (1 + t.a*t.b*spin b₁*spin b₂ + t.c*t.d*spin b₃*spin b₄ +
  t.a*t.c*t.e*spin b₁*spin b₃ + t.b*t.d*t.e*spin b₂*spin b₄ +
  t.a*t.d*t.e*spin b₁*spin b₄ + t.b*t.c*t.e*spin b₂*spin b₃ +
  t.a*t.b*t.c*t.d*spin b₁*spin b₂*spin b₃*spin b₄)/16

def pruning (t : Edges) (b₁ b₂ b₃ b₄ : Bool) : ℝ :=
  ∑ h : Bool, ∑ k : Bool,
  (1/2:ℝ) * transition t.a h b₁ * transition t.b h b₂ *
  transition t.e h k * transition t.c k b₃ * transition t.d k b₄

def dataProb (x y z D : ℝ) (b₁ b₂ b₃ b₄ : Bool) : ℝ :=
  (1 + x*(spin b₁*spin b₂ + spin b₃*spin b₄) +
  y*(spin b₁*spin b₃ + spin b₂*spin b₄) +
  z*(spin b₁*spin b₄ + spin b₂*spin b₃) +
  D*spin b₁*spin b₂*spin b₃*spin b₄)/16

def siteLoss (x y z D : ℝ) (t : Edges) : ℝ :=
  ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
    (siteProb t b₁ b₂ b₃ b₄ - dataProb x y z D b₁ b₂ b₃ b₄)^2

end EuclideanRepulsion
