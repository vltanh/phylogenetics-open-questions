module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Classical

noncomputable section

namespace FragmentMixture

structure GeometricMixture (C : Type*) where
  weight : C → ℝ
  continuation : C → ℝ

def geomPart {C : Type*} (m : GeometricMixture C) (c : C) (k : ℕ) : ℝ :=
  m.weight c * (1 - m.continuation c) * m.continuation c ^ k

def fragmentLength {C : Type*} [Fintype C] (m : GeometricMixture C) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∑ c, geomPart m c (n - 1)

def renewalStep {C : Type*} [Fintype C] (m : GeometricMixture C)
    (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, fragmentLength m (k + 1) * q (n - 1 - k)

def classPart {C : Type*} (m : GeometricMixture C)
    (q : ℕ → ℝ) (c : C) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, geomPart m c k * q (n - 1 - k)

inductive Kind where
  | matchStep | deletion | insertion
  deriving Fintype, DecidableEq

def openMass {C : Type*} [Fintype C] (m : GeometricMixture C)
    (F : Kind → C → ℝ) (start : ℝ) (tau : Option Kind → Kind → ℝ)
    (v : Kind) : ℝ :=
  start * tau none v +
    ∑ u, tau (some u) v * ∑ c, (1 - m.continuation c) * F u c

def oneArrival {C : Type*} [Fintype C] (m : GeometricMixture C)
    (F : Kind → C → ℝ) (start : ℝ) (tau : Option Kind → Kind → ℝ)
    (v : Kind) (c : C) : ℝ :=
  m.continuation c * F v c + m.weight c * openMass m F start tau v

def denseArrival {C : Type*} [Fintype C] (m : GeometricMixture C)
    (F : Kind → C → ℝ) (start : ℝ) (tau : Option Kind → Kind → ℝ)
    (v : Kind) (c : C) : ℝ :=
  m.continuation c * F v c + start * tau none v * m.weight c +
    ∑ u, ∑ d, F u d * (1 - m.continuation d) * tau (some u) v * m.weight c

def projectedMass {Ω H : Type*} [Fintype Ω] [DecidableEq H]
    (mass : Ω → ℝ) (project : Ω → H) (h : H) : ℝ :=
  ∑ x, if project x = h then mass x else 0

def rootedHistoryWeight {V : Type*} [Fintype V] [DecidableEq V]
    (root : V) (edges : Finset (V × V)) (Q : V → ℝ) (J : V → V → ℝ) : ℝ :=
  Q root * ∏ e ∈ edges, J e.1 e.2 / Q e.1

def childCount {V : Type*} [DecidableEq V] (edges : Finset (V × V)) (v : V) : ℕ :=
  (edges.filter fun e => e.1 = v).card

def cutoffRadius (hidden : ℕ) (q : ℕ → ℝ) (B : ℕ) : ℝ :=
  hidden * (1 - ∑ n ∈ Finset.range (B + 1), q n)

end FragmentMixture
