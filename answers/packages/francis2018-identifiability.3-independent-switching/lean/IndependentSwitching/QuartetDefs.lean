module

public import IndependentSwitching.TripodDefs
public import IndependentSwitching.LocalDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

structure Quartet {X : Type*} (S : Set X) extends Triple S where
  w : X
  hw : w ∈ S
  hxw : x ≠ w
  hyw : y ≠ w
  hzw : z ≠ w

namespace Quartet

variable {X : Type*} {S : Set X}

def xw (Q : Quartet S) : ActivePair S := ⟨(Q.x,Q.w),Q.hx,Q.hw,Q.hxw⟩
def yw (Q : Quartet S) : ActivePair S := ⟨(Q.y,Q.w),Q.hy,Q.hw,Q.hyw⟩
def zw (Q : Quartet S) : ActivePair S := ⟨(Q.z,Q.w),Q.hz,Q.hw,Q.hzw⟩

end Quartet

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

def quartetScore (a : A) (Q : Quartet S) (P : (X → A) → ℝ) : ℝ :=
  ∑ s, P s * (centered a (s Q.x) * centered a (s Q.y) *
    centered a (s Q.z) * centered a (s Q.w))

def crossDifference (a : A) (Q : Quartet S) (P : (X → A) → ℝ) : ℝ :=
  pairScore a Q.xy P * pairScore a Q.zw P - pairScore a Q.yz P * pairScore a Q.xw P

/-- The path products on a quartet with pendant fidelities u,v,s,t and internal fidelity h. -/
def quartetPaths (a : A) (Q : Quartet S) (P : (X → A) → ℝ) : Prop :=
  ∃ u v s t h : ℝ, 0 < u ∧ 0 < v ∧ 0 < s ∧ 0 < t ∧ 0 < h ∧ h ≤ 1 ∧
    quartetScore a Q P = u*v*s*t ∧
    ((pairScore a Q.xy P = u*v ∧ pairScore a Q.zw P = s*t ∧
      pairScore a Q.xz P = u*h*s ∧ pairScore a Q.yw P = v*h*t ∧
      pairScore a Q.yz P = v*h*s ∧ pairScore a Q.xw P = u*h*t) ∨
     (pairScore a Q.xz P = u*s ∧ pairScore a Q.yw P = v*t ∧
      pairScore a Q.xy P = u*h*v ∧ pairScore a Q.zw P = s*h*t ∧
      pairScore a Q.yz P = v*h*s ∧ pairScore a Q.xw P = u*h*t) ∨
     (pairScore a Q.xw P = u*t ∧ pairScore a Q.yz P = v*s ∧
      pairScore a Q.xz P = u*h*s ∧ pairScore a Q.yw P = v*h*t ∧
      pairScore a Q.xy P = u*h*v ∧ pairScore a Q.zw P = s*h*t))

def quartetLaw (C : Channel S a) (μ : Mutation A) : Prop :=
  ∀ b (Q : Quartet S), quartetPaths a Q (C.emission μ b).mass

/-- A parental choice with a leaf able to attach strictly between the parents.
The index j records other unresolved choices. The fourth leaf either avoids
the chosen coordinate or shares its ascent with the second leaf. -/
def crossing {S : Set X} (a : A) (P : (X → A) → ℝ) : Prop :=
  ∃ (Q : Quartet S) (n : ℕ) (_ : 0 < n) (R : Fin n × Bool → FiniteLaw (X → A)),
    (∀ s, P s = uniformMean (fun i => (R i).mass s)) ∧
    (∀ i, quartetPaths a Q (R i).mass) ∧
    (∃ (f g : Bool → ℝ) (c : ℝ),
      (∀ i, pairScore a Q.xy (R i).mass = f i.2 ∧ pairScore a Q.yz (R i).mass = g i.2 ∧
        pairScore a Q.xz (R i).mass = c) ∧
      ∀ j, (∃ u v, ∀ b, pairScore a Q.xw (R (j,b)).mass = u ∧
                          pairScore a Q.zw (R (j,b)).mass = v) ∨
        (∃ l, ∀ b, pairScore a Q.xw (R (j,b)).mass = l * f b ∧
                    pairScore a Q.zw (R (j,b)).mass = l * g b)) ∧
    (∃ i, 0 < crossDifference a Q (R i).mass) ∧
    (∃ i, crossDifference a Q (R i).mass < 0)

def binaryGeometry (C : Channel S a) (μ : Mutation A) (p : Switches C.r) : Prop :=
  (∃ i, p.val i = 1/2) →
    (shortSwing C p ∧ localPeel C p) ∨
      ∃ x : Persistent p → Bool, crossing (S := S) a (conditioned C μ p x)

/-- Joint spin probabilities for a binary tripod. The arguments x,y,z take values ±1. -/
def spinStar (u v w x y z : ℝ) : ℝ :=
  ((1+u*x)*(1+v*y)*(1+w*z) + (1-u*x)*(1-v*y)*(1-w*z)) / 16

end IndependentSwitching
