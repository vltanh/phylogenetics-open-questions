import Mathlib

open scoped BigOperators
open MeasureTheory

namespace SDMWeights

noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def product {n : ℕ} (x y : V n) : ℝ := ∑ i, x i * y i

def quad {n : ℕ} (G : M n n) (x : V n) : ℝ := product x (G.mulVec x)

noncomputable def l2 {n : ℕ} (x : V n) : ℝ := Real.sqrt (product x x)

def one {n : ℕ} : V n := fun _ => 1

def normalized {k : ℕ} (x : V k) : Prop := ∑ j, x j = (k : ℝ)

def tangent {k : ℕ} (x : V k) : Prop := ∑ j, x j = 0

def positive {k : ℕ} (x : V k) : Prop := ∀ j, 0 < x j

def pd {n : ℕ} (G : M n n) : Prop :=
  G.transpose = G ∧ ∀ x : V n, x ≠ 0 → 0 < quad G x

def psd {n : ℕ} (G : M n n) : Prop :=
  G.transpose = G ∧ ∀ x : V n, 0 ≤ quad G x

def exactScale {r k : ℕ} (L : M r k) (x : V k) : Prop :=
  normalized x ∧ positive x ∧ L.mulVec x = 0

def identifiable {r k : ℕ} (L : M r k) : Prop :=
  ∀ h : V k, tangent h → L.mulVec h = 0 → h = 0

def scaleDesign {m k : ℕ} (locus : Fin m → Fin k) (y : V m) : M m k :=
  fun i j => if locus i = j then y i else 0

def contrastPanel {m r k : ℕ} (C : M r m) (locus : Fin m → Fin k) (y : V m) : M r k :=
  C * scaleDesign locus y

def profiles {m r b : ℕ} (C : M r m) (B : M m b) : Prop :=
  Function.Surjective C.mulVec ∧
    ∀ v : V m, C.mulVec v = 0 ↔ ∃ a : V b, B.mulVec a = v

def gram {r k : ℕ} (G : M r r) (A B : M r k) : M k k := A.transpose * G * B

def meanMatrix {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {r k : ℕ} (A : Ω → M r k) : M r k :=
  fun i j => ∫ ω, A ω i j ∂ν

def squareIntegrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {r k : ℕ} (A : Ω → M r k) : Prop :=
  ∀ i j, MemLp (fun ω => A ω i j) 2 ν

def minOnNormalized {k : ℕ} (H : M k k) (x : V k) : Prop :=
  normalized x ∧ ∀ z : V k, normalized z → quad H x ≤ quad H z

def minOnPositiveNormalized {k : ℕ} (H : M k k) (x : V k) : Prop :=
  normalized x ∧ positive x ∧
    ∀ z : V k, normalized z → positive z → quad H x ≤ quad H z

def crossNumerator {r k R : ℕ} (G : M r r) (A : Fin R → M r k) : M k k :=
  ∑ i, ∑ j, if i ≠ j then gram G (A i) (A j) else 0

noncomputable def corrected {r k R : ℕ} (G : M r r) (A : Fin R → M r k) : M k k :=
  (((R : ℝ) * ((R : ℝ) - 1))⁻¹) • crossNumerator G A

def tangentBasis {k : ℕ} (N : M k (k - 1)) : Prop :=
  N.transpose * N = 1 ∧ ∀ h : V k, tangent h ↔ ∃ z : V (k - 1), N.mulVec z = h

noncomputable def candidate {k : ℕ} (N : M k (k - 1)) (H : M k k) : V k :=
  one - N.mulVec (((N.transpose * H * N)⁻¹).mulVec (N.transpose.mulVec (H.mulVec one)))

end

end SDMWeights
