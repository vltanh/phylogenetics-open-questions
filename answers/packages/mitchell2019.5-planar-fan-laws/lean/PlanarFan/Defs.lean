import Mathlib

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter

noncomputable section
open scoped Classical

namespace PlanarFan

abbrev Point := ℝ × ℝ

def sqNorm (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

def dot (p u : Point) : ℝ := p.1 * u.1 + p.2 * u.2

def UnitRay (u : Point) : Prop := sqNorm u = 1

def rayPoint (u : Point) (a : ℝ) : Point := (a * u.1, a * u.2)

def sqDistance (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def rayDistanceSq (p u : Point) : ℝ := sqNorm p - (max (dot p u) 0) ^ 2

def RejectAll {n : ℕ} (u : Fin n → Point) (p : Point) (t : ℝ) : Prop :=
  ∀ i, t < rayDistanceSq p (u i)

def normalizer : ℝ := Real.sqrt (2 * Real.pi)

def normalPdf (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2) / normalizer

def normalTail (x : ℝ) : ℝ := (1 : ℝ) / 2 - ∫ s in (0 : ℝ)..x, normalPdf s

def edgePrimitive (c A B r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, normalPdf (s - B) * normalTail (c * s - A)

def edgeSquaredCDF (c A B t : ℝ) : ℝ := edgePrimitive c A B (Real.sqrt t)

def edgeDensity (c A B t : ℝ) : ℝ :=
  normalPdf (Real.sqrt t - B) * normalTail (c * Real.sqrt t - A) /
    (2 * Real.sqrt t)

def tailProfile {n : ℕ} (c w : Fin n → ℝ) (A D x : ℝ) : ℝ :=
  A + D * x + ∑ i, w i * normalTail (c i * x)

def profileSlope {n : ℕ} (c w : Fin n → ℝ) (D x : ℝ) : ℝ :=
  D - ∑ i, w i * c i * normalPdf (c i * x)

def samplePoint (k : ℕ) : ℝ := Real.sqrt (2 * ((k : ℝ) + 1))

def gaussianWeight (mu p : Point) : ℝ≥0∞ :=
  ENNReal.ofReal (normalPdf (p.1 - mu.1) * normalPdf (p.2 - mu.2))

def rejectionWeight {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ)
    (p : Point) : ℝ≥0∞ :=
  if RejectAll u p t then gaussianWeight mu p else 0

def gaussianRayTail {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, rejectionWeight u mu t p

def polarRayTail {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in polarCoord.target,
    ENNReal.ofReal p.1 • rejectionWeight u mu t (polarCoord.symm p)

end PlanarFan
