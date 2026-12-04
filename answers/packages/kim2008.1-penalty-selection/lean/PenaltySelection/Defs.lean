import Mathlib

open scoped BigOperators

noncomputable section

namespace PenaltySelection

abbrev Branch (b : ℕ) := Fin b → ℝ
abbrev Fits (N b : ℕ) := Fin N → Branch b

def cube {b : ℕ} (M : ℝ) (x : Branch b) : Prop :=
  ∀ e, x e ∈ Set.Icc (0 : ℝ) M

def squaredDist {b : ℕ} (u v : Branch b) : ℝ :=
  ∑ j, (u j - v j)^2

def centroid {N b : ℕ} (x : Fits N b) : Branch b :=
  fun j => (∑ i, x i j) / (N : ℝ)

def siteVariance {N b : ℕ} (x : Fits N b) : ℝ :=
  (∑ i, squaredDist (x i) (centroid x)) / (N : ℝ)

def jointScore {N b : ℕ} (η : ℝ) (prob : Fin N → Branch b → ℝ)
    (c : Branch b) (x : Fits N b) : ℝ :=
  (∑ i, (Real.log (prob i (x i)) - η * squaredDist (x i) c)) / (N : ℝ)

def plScore {N b : ℕ} (η : ℝ) (prob : Fin N → Branch b → ℝ)
    (x : Fits N b) : ℝ :=
  jointScore η prob (centroid x) x

def valid {N b : ℕ} (B : Set (Branch b)) (prob : Fin N → Branch b → ℝ)
    (x : Fits N b) : Prop :=
  ∀ i, x i ∈ B ∧ 0 < prob i (x i)

def profileValue {N b : ℕ} (B : Set (Branch b)) (η : ℝ)
    (prob : Fin N → Branch b → ℝ) (c : Branch b) : ℝ :=
  (∑ i, sSup {z | ∃ u ∈ B, 0 < prob i u ∧
     z = Real.log (prob i u) - η * squaredDist u c}) / (N : ℝ)

def jcEntry (p : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 1 - p else p / 3

def pmf {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def predictive {Ω : Type} [Fintype Ω] {N : ℕ} (q : Fin N → Ω → ℝ)
    (ε : ℝ) (x : Ω) : ℝ :=
  (1 - ε) * (∑ i, q i x) / (N : ℝ) + ε / (Fintype.card Ω : ℝ)

def expected {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) : ℝ :=
  ∑ w, p w * f w

def risk {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  expected p (fun x => -Real.log (q x))

def pairLoss {Ω : Type} {A : ℕ} (q : Fin A → Ω → ℝ) (a b : Fin A) (x : Ω) : ℝ :=
  -Real.log (q a x) + Real.log (q b x)

def sampleMean {Ω : Type} {n : ℕ} (f : Ω → ℝ) (x : Fin n → Ω) : ℝ :=
  (∑ i, f (x i)) / (n : ℝ)

def sampleVariance {Ω : Type} {n : ℕ} (f : Ω → ℝ) (x : Fin n → Ω) : ℝ :=
  (∑ i, (f (x i) - sampleMean f x)^2) / ((n : ℝ) - 1)

def pairRadius {Ω : Type} {n A : ℕ} (q : Fin A → Ω → ℝ)
    (α B : ℝ) (x : Fin n → Ω) (a b : Fin A) : ℝ := by
  classical
  exact if q a = q b then 0 else
    let J : ℝ := (A.choose 2 : ℝ)
    let H := B * Real.sqrt (2 * Real.log (4 * J / α) / (n : ℝ))
    let E := Real.sqrt (2 * sampleVariance (pairLoss q a b) x *
      Real.log (8 * J / α) / (n : ℝ)) +
      14 * B * Real.log (8 * J / α) / (3 * ((n : ℝ) - 1))
    min H E

def iidMass {Ω : Type} [Fintype Ω] {n : ℕ} (p : Ω → ℝ)
    (E : (Fin n → Ω) → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then ∏ i, p (x i) else 0

def covered {A : ℕ} (r : Fin A → ℝ) (d h : Fin A → Fin A → ℝ) : Prop :=
  ∀ a b, a ≠ b → |d a b - (r a - r b)| ≤ h a b

def retained {A : ℕ} (d h : Fin A → Fin A → ℝ) (a : Fin A) : Prop :=
  ∀ b, a ≠ b → d a b ≤ h a b

abbrev Pattern := Fin 4 → Fin 4
abbrev Split := Fin 3

def indices (s : Split) : Fin 4 → Fin 4 :=
  if s = 0 then ![0,1,2,3] else if s = 1 then ![0,2,1,3] else ![0,3,1,2]

def quartetLaw (s : Split) (v : Branch 5) (x : Pattern) : ℝ :=
  let a := (indices s) 0
  let b := (indices s) 1
  let c := (indices s) 2
  let d := (indices s) 3
  ∑ u : Fin 4, ∑ w : Fin 4, (1 / 4 : ℝ) * jcEntry (v 4) u w *
    jcEntry (v (Fin.castSucc a)) u (x a) * jcEntry (v (Fin.castSucc b)) u (x b) *
    jcEntry (v (Fin.castSucc c)) w (x c) * jcEntry (v (Fin.castSucc d)) w (x d)

def signA (i : Fin 4) : ℝ := if i.val % 2 = 0 then 1 else -1
def signB (i : Fin 4) : ℝ := if i.val / 2 = 0 then 1 else -1

def character (s : Split) (x : Pattern) : ℝ :=
  signA (x ((indices s) 0)) * signA (x ((indices s) 1)) *
  signB (x ((indices s) 2)) * signB (x ((indices s) 3))

def fidelity (p : ℝ) : ℝ := 1 - 4 * p / 3

def pendant (v : Branch 5) : ℝ :=
  ∏ e : Fin 4, fidelity (v (Fin.castSucc e))

def mixture {m : ℕ} (w : Fin m → ℝ) (s : Split) (v : Fin m → Branch 5)
    (x : Pattern) : ℝ :=
  ∑ i, w i * quartetLaw s (v i) x

def totalVariation {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  (∑ w, |p w - q w|) / 2

def kl {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ w, if p w = 0 then 0 else p w * Real.log (p w / q w)

end PenaltySelection
