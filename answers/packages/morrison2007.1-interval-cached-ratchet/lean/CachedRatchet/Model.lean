import Mathlib

open scoped BigOperators

namespace CachedRatchet

abbrev SiteVector (m : ℕ) := Fin m → ℚ

def dot {m : ℕ} (w x : SiteVector m) : ℚ :=
  ∑ i, w i * x i

def FeasibleVector {m k : ℕ} (x u : SiteVector m)
    (v : Fin k → SiteVector m) (upper : Fin k → ℚ) : Prop :=
  (∀ i, x i ≤ u i) ∧ ∀ j, dot (v j) x ≤ upper j

def residual {m k : ℕ} (w : SiteVector m) (v : Fin k → SiteVector m)
    (coeff : Fin k → ℚ) : SiteVector m :=
  fun i => w i - ∑ j, coeff j * v j i

def FeasibleCoeff {m k : ℕ} (w : SiteVector m) (v : Fin k → SiteVector m)
    (coeff : Fin k → ℚ) : Prop :=
  (∀ j, 0 ≤ coeff j) ∧ ∀ i, 0 ≤ residual w v coeff i

def certificate {m k : ℕ} (w u : SiteVector m)
    (v : Fin k → SiteVector m) (upper coeff : Fin k → ℚ) : ℚ :=
  (∑ j, coeff j * upper j) + dot (residual w v coeff) u

def scoreProduct {m : ℕ} (w : Fin m → ℕ) (p : SiteVector m) : ℚ :=
  ∏ i, p i ^ w i

def rankLE (score₁ score₂ : ℚ) (priority₁ priority₂ : ℕ) : Prop :=
  score₁ < score₂ ∨ score₁ = score₂ ∧ priority₂ ≤ priority₁

def Eligible {T : Type} (score : T → ℚ) (start t : T) : Prop :=
  start = t ∨ score start < score t

def Winner {T : Type} (score : T → ℚ) (priority : T → ℕ)
    (choices : Set T) (start winner : T) : Prop :=
  winner ∈ choices ∧ Eligible score start winner ∧
    ∀ t ∈ choices, Eligible score start t →
      rankLE (score t) (score winner) (priority t) (priority winner)

def InBox {m : ℕ} (lo hi p : SiteVector m) : Prop :=
  ∀ i, lo i ≤ p i ∧ p i ≤ hi i

def IsCorner {m : ℕ} (lo hi p : SiteVector m) : Prop :=
  ∀ i, p i = lo i ∨ p i = hi i

def CoordinateAffine {m : ℕ} (f : SiteVector m → ℚ) : Prop :=
  ∀ i p q, (∀ j, j ≠ i → p j = q j) →
    ∀ a : ℚ, 0 ≤ a ∧ a ≤ 1 →
      f (fun j => (1 - a) * p j + a * q j) = (1 - a) * f p + a * f q

def cfnPattern {m n : ℕ} (edges : Fin m → Fin n × Fin n)
    (observed : Fin n → Option Bool) (p : SiteVector m) : ℚ :=
  (1 / 2 : ℚ) * ∑ s : Fin n → Bool,
    if ∀ i, (observed i).isSome → observed i = some (s i) then
      ∏ j, if s (edges j).1 = s (edges j).2 then 1 - p j else p j
    else 0

def phase {T : Type} (step : T → T) : ℕ → T → T
  | 0, t => t
  | b + 1, t => phase step b (step t)

def phases {W T : Type} (step : W → T → T) (plan : ℕ → T → W × ℕ) :
    ℕ → T → T
  | 0, t => t
  | j + 1, t =>
      let prev := phases step plan j t
      let (w, cap) := plan j prev
      phase (step w) cap prev

end CachedRatchet
