import Mathlib

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace AlternativePenalties

abbrev Vec (n : ℕ) := Fin n → ℝ

def simplex {n : ℕ} (v : Vec n) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

def posSimplex {n : ℕ} (v : Vec n) : Prop :=
  (∀ i, 0 < v i) ∧ ∑ i, v i = 1

def inner {n : ℕ} (v w : Vec n) : ℝ := ∑ j, v j * w j

def normSq {n : ℕ} (v : Vec n) : ℝ := inner v v

def norm2 {n : ℕ} (v : Vec n) : ℝ := Real.sqrt (normSq v)

def center {n : ℕ} (v : Vec n) : Vec n :=
  fun j => v j - (∑ k, v k) / (n : ℝ)

def entropy {n : ℕ} (p : Vec n) : ℝ := -(∑ j, p j * Real.log (p j))

def kl {n : ℕ} (p q : Vec n) : ℝ :=
  ∑ j, if p j = 0 then 0 else p j * Real.log (p j / q j)

def average {n k : ℕ} (a : Vec n) (p : Fin n → Vec k) : Vec k :=
  fun j => ∑ i, a i * p i j

def jensenShannon {n k : ℕ} (a : Vec n) (p : Fin n → Vec k) : ℝ :=
  entropy (average a p) - ∑ i, a i * entropy (p i)

def totals {n b : ℕ} (B : Fin n → Vec b) : Vec n := fun i => ∑ j, B i j

def profileDenom {n b : ℕ} (a : Vec n) (B : Fin n → Vec b) : ℝ :=
  ∑ i, a i * (totals B i)^2

def olsenCenter {n b : ℕ} (a : Vec n) (B : Fin n → Vec b) : Vec b :=
  fun e => (∑ i, a i * totals B i * B i e) / profileDenom a B

def olsenScore {n b : ℕ} (a : Vec n) (B : Fin n → Vec b) (v : Vec b) : ℝ :=
  ∑ i, a i * normSq (fun e => B i e - totals B i * v e)

def olsenPenalty {n b : ℕ} (a : Vec n) (B : Fin n → Vec b) : ℝ :=
  olsenScore a B (olsenCenter a B)

def rateMoments {K q : ℕ} (r w : Vec K) : Vec q :=
  fun j => ∑ k, r k ^ (j.val + 1) * w k

def siteMix {K : ℕ} (w l : Vec K) : ℝ := inner w l

def ratePosterior {K : ℕ} (w l : Vec K) : Vec K :=
  fun k => w k * l k / siteMix w l

def mixtureLL {n K : ℕ} (f : Vec n) (sites : Fin n → Vec K) (w : Vec K) : ℝ :=
  ∑ i, f i * Real.log (siteMix w (sites i))

def llGradient {n K : ℕ} (f : Vec n) (sites : Fin n → Vec K) (w : Vec K) : Vec K :=
  fun j => ∑ i, f i * sites i j / siteMix w (sites i)

def penalizedMix {n K q : ℕ} (f : Vec n) (sites : Fin n → Vec K)
    (r π : Vec K) (strength : ℝ) (w : Vec K) : ℝ :=
  mixtureLL f sites w - strength * normSq ((rateMoments (q := q) r w) - rateMoments r π)

def penalizedGrad {n K q : ℕ} (f : Vec n) (sites : Fin n → Vec K)
    (r π : Vec K) (strength : ℝ) (w : Vec K) : Vec K :=
  fun k => llGradient f sites w k - 2 * strength *
    ∑ j : Fin q, r k ^ (j.val + 1) *
      ((rateMoments (q := q) r w) j - (rateMoments (q := q) r π) j)

def jcPair (fidelity : ℝ) (matched : Bool) : ℝ :=
  if matched then (1 + 3 * fidelity) / 16 else (1 - fidelity) / 16

def totalVariation {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def atomLaw {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def rateMixture {Ω : Type} (ν : Measure ℝ) (p : ℝ → Ω → ℝ) : Ω → ℝ :=
  fun x => ∫ r, p r x ∂ν

end AlternativePenalties
