import Mathlib

set_option autoImplicit false

namespace LocalHitOddsChallenge

open scoped BigOperators

structure Parameters (A B : Type*) where
  p : A → ℝ
  q : B → ℝ
  alpha : ℝ
  eta : ℝ
  w : A → B → ℝ
  openX : ℝ
  openY : ℝ
  extX : ℝ
  extY : ℝ
  theta : ℝ
  ordered : Bool

def Valid {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B) : Prop :=
  (∀ a, 0 < s.p a) ∧ (∀ b, 0 < s.q b) ∧
  (∑ a, s.p a) = 1 ∧ (∑ b, s.q b) = 1 ∧
  (∀ a b, 0 < s.w a b) ∧
  (0 < s.alpha ∧ s.alpha < 1) ∧ (0 < s.eta ∧ s.eta < 1) ∧
  0 < s.openX ∧ 0 < s.openY ∧ 0 < s.extX ∧ 0 < s.extY ∧ 0 < s.theta

abbrev Block (A B : Type*) := List A × List B
abbrev Core (A B : Type*) := (A × B) × List (Block A B × A × B)

/-- The leading spacer and the ordered cores, each followed by its spacer. -/
abbrev Outcome (A B : Type*) := Block A B × List (Core A B × Block A B)

def CoreAllowed {A B : Type*} (ordered : Bool) (c : Core A B) : Prop :=
  ∀ entry ∈ c.2, ordered = true ∨ entry.1.1 = [] ∨ entry.1.2 = []

def Allowed {A B : Type*} (ordered multi : Bool) (a : Outcome A B) : Prop :=
  (multi = true ∨ a.2.length ≤ 1) ∧ ∀ part ∈ a.2, CoreAllowed ordered part.1

def coreQuery {A B : Type*} (c : Core A B) : List A :=
  c.1.1 :: c.2.flatMap (fun entry => entry.1.1 ++ [entry.2.1])

def coreTarget {A B : Type*} (c : Core A B) : List B :=
  c.1.2 :: c.2.flatMap (fun entry => entry.1.2 ++ [entry.2.2])

def query {A B : Type*} (a : Outcome A B) : List A :=
  a.1.1 ++ a.2.flatMap (fun part => coreQuery part.1 ++ part.2.1)

def target {A B : Type*} (a : Outcome A B) : List B :=
  a.1.2 ++ a.2.flatMap (fun part => coreTarget part.1 ++ part.2.2)

noncomputable def gapWeight (opening extension : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => opening * extension^k

noncomputable def coreWeight {A B : Type*} (s : Parameters A B) (c : Core A B) : ℝ :=
  s.w c.1.1 c.1.2 * (c.2.map (fun x =>
    gapWeight s.openX s.extX x.1.1.length * gapWeight s.openY s.extY x.1.2.length *
      s.w x.2.1 x.2.2)).prod

noncomputable def pathWeight {A B : Type*} (s : Parameters A B) (a : Outcome A B) : ℝ :=
  s.theta^a.2.length * (a.2.map (fun part => coreWeight s part.1)).prod

noncomputable def nullMass {A B : Type*} (s : Parameters A B)
    (x : List A) (y : List B) : ℝ :=
  (1 - s.alpha) * (1 - s.eta) * (x.map (fun a => s.alpha * s.p a)).prod *
    (y.map (fun b => s.eta * s.q b)).prod

noncomputable def markedMass {A B : Type*} (s : Parameters A B)
    (multi : Bool) (a : Outcome A B) : ℝ := by
  classical
  exact if Allowed s.ordered multi a then nullMass s (query a) (target a) * pathWeight s a else 0

noncomputable def spacerMass {A B : Type*} (s : Parameters A B) : ℝ :=
  1 / ((1 - s.alpha) * (1 - s.eta))

noncomputable def gapFactor {A B : Type*} (s : Parameters A B) : ℝ :=
  let gX := s.alpha * s.openX / (1 - s.alpha * s.extX)
  let gY := s.eta * s.openY / (1 - s.eta * s.extY)
  if s.ordered then (1 + gX) * (1 + gY) else 1 + gX + gY

noncomputable def matchMass {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B) : ℝ :=
  s.alpha * s.eta * ∑ a, ∑ b, s.p a * s.q b * s.w a b

noncomputable def totalCoreMass {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) : ℝ :=
  matchMass s / (1 - matchMass s * gapFactor s)

noncomputable def hitMass {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B) : ℝ :=
  s.theta * spacerMass s * totalCoreMass s

def FiniteCore {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B) : Prop :=
  s.alpha * s.extX < 1 ∧ s.eta * s.extY < 1 ∧ matchMass s * gapFactor s < 1

noncomputable def shift {A B : Type*} (s : Parameters A B) (u c : ℝ) : Parameters A B :=
  { s with w := fun a b => s.w a b * u ^ (-c) }

noncomputable def bodyMass {A B : Type*} (s : Parameters A B) (c : Core A B) : ℝ :=
  let x := coreQuery c
  let y := coreTarget c
  ((x.map fun a => s.alpha * s.p a).prod) *
    ((y.map fun b => s.eta * s.q b).prod) * coreWeight s c

noncomputable def generatorMass {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (multi : Bool) (a : Outcome A B) : ℝ := by
  classical
  let v := hitMass s
  let countProb := v^a.2.length * if multi then 1 - v else (1 + v)⁻¹
  exact if Allowed s.ordered multi a then
    countProb * nullMass s a.1.1 a.1.2 *
      (a.2.map (fun part => bodyMass s part.1 / totalCoreMass s *
        nullMass s part.2.1 part.2.2)).prod
  else 0

structure Cell where
  matchState : ℝ
  gapX : ℝ
  gapY : ℝ
  prefix : ℝ

noncomputable def dp {A B : Type*} (s : Parameters A B) (multi : Bool)
    (w : ℕ → ℕ → ℝ) (i j : ℕ) : Cell :=
  match i, j with
  | 0, _ | _, 0 => ⟨0, 0, 0, 0⟩
  | i+1, j+1 =>
    let diag := dp s multi w i j
    let above := dp s multi w i (j+1)
    let left := dp s multi w (i+1) j
    let m := w i j * (1 + (if multi then s.theta * diag.prefix else 0) +
      diag.matchState + diag.gapX + diag.gapY)
    let x := s.openX * above.matchState + s.extX * above.gapX
    let y := s.openY * left.matchState + s.extY * left.gapY +
      (if s.ordered then s.openY * left.gapX else 0)
    ⟨m, x, y, above.prefix + left.prefix - diag.prefix + m⟩
termination_by i + j

noncomputable def finiteScore {A B : Type*} (s : Parameters A B) (multi : Bool)
    (w : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  1 + s.theta * (dp s multi w m n).prefix

noncomputable def lettersMass {A : Type*} {n : ℕ} (p : A → ℝ) (x : Fin n → A) : ℝ :=
  ∏ i, p (x i)

noncomputable def observed {A B : Type*} (s : Parameters A B) {m n : ℕ}
    (x : Fin m → A) (y : Fin n → B) (i j : ℕ) : ℝ :=
  if hi : i < m then if hj : j < n then s.w (x ⟨i, hi⟩) (y ⟨j, hj⟩) else 0 else 0

noncomputable def queryAverage {A B : Type*} [Fintype B] (s : Parameters A B) {m : ℕ}
    (x : Fin m → A) (i _ : ℕ) : ℝ :=
  if hi : i < m then ∑ b, s.q b * s.w (x ⟨i, hi⟩) b else 0

noncomputable def averageMatch {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (_ _ : ℕ) : ℝ :=
  ∑ a, ∑ b, s.p a * s.q b * s.w a b


open scoped BigOperators

/-- The geometric length and residue law is a normalized independent null. -/
theorem null_normalized {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    HasSum (fun xy : List A × List B => nullMass s xy.1 xy.2) 1 := by
  sorry

/-- Theorem 1, single-core exact cutoff. -/
theorem single_cutoff {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    Summable (markedMass s false) ↔ FiniteCore s := by
  sorry

/-- Theorem 1, single-core exact common normalizer. -/
theorem single_normalizer {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) :
    HasSum (markedMass s false) (1 + hitMass s) := by
  sorry

/-- Theorem 1, the exact marginal mass for each specified number of cores. -/
theorem count_mass {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) (k : ℕ) :
    HasSum (fun a : Outcome A B =>
      if a.2.length = k then markedMass s true a else 0) ((hitMass s)^k) := by
  sorry

/-- Theorem 1, unrestricted core-count normalizability and cutoff. -/
theorem multiple_cutoff {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    Summable (markedMass s true) ↔ (FiniteCore s ∧ hitMass s < 1) := by
  sorry

/-- Theorem 1, geometric normalizer over all marked configurations. -/
theorem multiple_normalizer {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) (hcount : hitMass s < 1) :
    HasSum (markedMass s true) (1 / (1 - hitMass s)) := by
  sorry

/-- Theorem 1, the product generator has the same individual path masses. -/
theorem generator_path_ratio {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (hf : FiniteCore s) (multi : Bool)
    (hm : multi = true → hitMass s < 1) (a : Outcome A B) :
    generatorMass s multi a =
      markedMass s multi a * (if multi then 1 - hitMass s else (1 + hitMass s)⁻¹) := by
  sorry

/-- Corollary 2, threshold for a common shift of the substitution scores. -/
theorem shift_cutoff {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) (u c : ℝ) (hu : 1 < u)
    (hx : s.alpha * s.extX < 1) (hy : s.eta * s.extY < 1) (multi : Bool) :
    Summable (markedMass (shift s u c) multi) ↔
      Real.log (matchMass s * (gapFactor s + if multi then s.theta * spacerMass s else 0)) /
        Real.log u < c := by
  sorry

/-- Theorem 3, exact finite target normalization for a given query. -/
theorem finite_target {A B : Type*} [Fintype B] (s : Parameters A B) (multi : Bool)
    (m n : ℕ) (x : Fin m → A) (hq : (∑ b, s.q b) = 1) :
    (∑ y : Fin n → B, lettersMass s.q y * finiteScore s multi (observed s x y) m n) =
      finiteScore s multi (queryAverage s x) m n := by
  sorry

/-- Theorem 3, exact finite normalization when both words have prescribed lengths. -/
theorem finite_both {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B) (multi : Bool)
    (m n : ℕ) (hp : (∑ a, s.p a) = 1) (hq : (∑ b, s.q b) = 1) :
    (∑ x : Fin m → A, ∑ y : Fin n → B,
      lettersMass s.p x * lettersMass s.q y * finiteScore s multi (observed s x y) m n) =
      finiteScore s multi (averageMatch s) m n := by
  sorry

end LocalHitOddsChallenge
