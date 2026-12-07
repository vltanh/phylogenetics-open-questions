module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace RateSaturation

-- BEGIN SHARED DEFINITIONS

inductive Link where
  | rational
  | exponential

noncomputable def boundedRate (link : Link) (gamma x : ℝ) : ℝ :=
  match link with
  | .rational => x / (1 + gamma * x)
  | .exponential => if gamma = 0 then x else (1 - Real.exp (-gamma * x)) / gamma

noncomputable def rateRatio (link : Link) (gamma p q r : ℝ) : ℝ :=
  boundedRate link gamma (q * r) / boundedRate link gamma (p * r)

noncomputable def transition {H : Type} [DecidableEq H]
    (frequency : H → ℝ) (persistence : ℝ) (c d : H) : ℝ :=
  (if c = d then persistence else 0) + (1 - persistence) * frequency d

noncomputable def pathLikelihood {H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (frequency : H → ℝ) (persistence : ℝ) (emission : Fin (n + 1) → H → ℝ) : ℝ :=
  ∑ h : Fin (n + 1) → H,
    frequency (h 0) * emission 0 (h 0) *
      ∏ i : Fin n,
        transition frequency persistence (h i.castSucc) (h i.succ) * emission i.succ (h i.succ)

noncomputable def forwardEntry {H : Type} [Fintype H] {n : ℕ}
    (frequency : H → ℝ) (persistence : ℝ) (emission : Fin (n + 1) → H → ℝ) :
    ℕ → H → ℝ
  | 0, c => frequency c * emission 0 c
  | i + 1, c =>
      if hi : i < n then
        let previous := forwardEntry frequency persistence emission i
        emission (⟨i, hi⟩ : Fin n).succ c *
          (persistence * previous c + (1 - persistence) * frequency c * (∑ d, previous d))
      else 0

noncomputable def forwardLikelihood {H : Type} [Fintype H] {n : ℕ}
    (frequency : H → ℝ) (persistence : ℝ) (emission : Fin (n + 1) → H → ℝ) : ℝ :=
  ∑ c : H, forwardEntry frequency persistence emission n c

noncomputable def mismatch (distance effective : ℝ) : ℝ :=
  3 / 4 * (1 - Real.exp (-4 * distance * effective / 3))

noncomputable def fromMismatch (distance probability : ℝ) : ℝ :=
  -3 / (4 * distance) * Real.log (1 - 4 * probability / 3)

structure Model where
  highMass : ℝ
  persistence : ℝ
  slow : ℝ
  fast : ℝ
  gamma : ℝ

def Model.valid (m : Model) : Prop :=
  0 < m.highMass ∧ m.highMass < 1 ∧
  0 < m.persistence ∧ m.persistence < 1 ∧
  0 ≤ m.slow ∧ m.slow < m.fast ∧ 0 ≤ m.gamma

noncomputable def Model.freq (m : Model) (c : Bool) : ℝ :=
  if c then m.highMass else 1 - m.highMass

def Model.rate (m : Model) (c : Bool) : ℝ :=
  if c then m.fast else m.slow

noncomputable def observed (p : ℝ) (y : Bool) : ℝ :=
  if y then p else 1 - p

noncomputable def bit (y : Bool) : ℝ :=
  if y then 1 else 0

noncomputable def phaseLaw (link : Link) (m : Model) (distance phase : ℝ)
    (period : ℕ) (y : Fin 3 → Bool) : ℝ :=
  pathLikelihood m.freq (m.persistence ^ period)
    (fun i c => observed (mismatch distance (boundedRate link m.gamma (phase * m.rate c))) (y i))

noncomputable def blockLaw {periodMinusOne : ℕ} (link : Link) (m : Model)
    (distance : ℝ) (phases : Fin (periodMinusOne + 1) → ℝ)
    (y : Fin (3 * periodMinusOne + 2 + 1) → Bool) : ℝ :=
  pathLikelihood m.freq m.persistence (fun i c =>
    let phase := phases ⟨i.val % (periodMinusOne + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
    observed (mismatch distance (boundedRate link m.gamma (phase * m.rate c))) (y i))

noncomputable def constantLaw {n : ℕ} (link : Link) (m : Model) (distance p : ℝ)
    (y : Fin (n + 1) → Bool) : ℝ :=
  pathLikelihood m.freq m.persistence (fun i c =>
    observed (mismatch distance (boundedRate link m.gamma (p * m.rate c))) (y i))

noncomputable def expectedLog {X : Type} [Fintype X] (truth fitted : X → ℝ) : ℝ :=
  ∑ x : X, truth x * Real.log (fitted x)

noncomputable def totalVariation {X : Type} [Fintype X] (law₁ law₂ : X → ℝ) : ℝ :=
  (∑ x : X, |law₁ x - law₂ x|) / 2

structure TripleMoments where
  mean : ℝ
  cov₁ : ℝ
  cov₂ : ℝ
  third : ℝ

noncomputable def moments (law : (Fin 3 → Bool) → ℝ) : TripleMoments :=
  let mean := ∑ y : Fin 3 → Bool, bit (y 0) * law y
  ⟨mean,
    ∑ y : Fin 3 → Bool, (bit (y 0) - mean) * (bit (y 1) - mean) * law y,
    ∑ y : Fin 3 → Bool, (bit (y 0) - mean) * (bit (y 2) - mean) * law y,
    ∑ y : Fin 3 → Bool, (bit (y 0) - mean) * (bit (y 1) - mean) * (bit (y 2) - mean) * law y⟩

noncomputable def decodePhase (info : TripleMoments) (period : ℕ) (distance : ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let theta := info.cov₂ / info.cov₁
  let v := info.cov₁ / theta
  let b := info.third / (theta ^ 2 * v)
  let gap := Real.sqrt (b ^ 2 + 4 * v)
  let pi := (1 - b / gap) / 2
  let u₀ := info.mean - pi * gap
  (pi, Real.rpow theta (1 / (period : ℝ)), fromMismatch distance u₀,
    fromMismatch distance (u₀ + gap))

noncomputable def rationalCap (p q vp vq : ℝ) : ℝ :=
  (q / vq - p / vp) / (q - p)

noncomputable def inverseRegional (link : Link) (p gamma v : ℝ) : ℝ :=
  match link with
  | .rational => v / (p * (1 - gamma * v))
  | .exponential => if gamma = 0 then v / p
    else -Real.log (1 - gamma * v) / (gamma * p)

-- END SHARED DEFINITIONS

end RateSaturation
