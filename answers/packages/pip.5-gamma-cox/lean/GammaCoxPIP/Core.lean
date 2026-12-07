module

public import Mathlib

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace GammaCoxPIP

noncomputable section

structure Tree (m : ℕ) where
  root : Fin m
  parent : Fin m → Fin m
  parent_root : parent root = root
  parent_lt : ∀ v, v ≠ root → (parent v).val < v.val
  length : Fin m → ℝ
  length_pos : ∀ v, v ≠ root → 0 < length v

variable {m : ℕ}

def children (T : Tree m) (v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun w => w ≠ T.root ∧ T.parent w = v)

def up (T : Tree m) (v : Fin m) : ℕ → Fin m
  | 0 => v
  | k + 1 => T.parent (up T v k)

def ancestor (T : Tree m) (v w : Fin m) : Prop :=
  ∃ k : Fin (m + 1), up T w k.val = v

instance (T : Tree m) (v w : Fin m) : Decidable (ancestor T v w) :=
  inferInstanceAs (Decidable (∃ k : Fin (m + 1), up T w k.val = v))

structure Model (T : Tree m) (A : Type*) [Fintype A] where
  deletion : ℝ
  deletion_pos : 0 < deletion
  pi : A → ℝ
  pi_nonneg : ∀ a, 0 ≤ pi a
  pi_sum : ∑ a, pi a = 1
  subst : Fin m → A → A → ℝ
  subst_nonneg : ∀ v a b, 0 ≤ subst v a b
  subst_rows : ∀ v a, ∑ b, subst v a b = 1
  stationary : ∀ v b, ∑ a, pi a * subst v a b = pi b

structure Prior (m : ℕ) where
  shape : Fin m → ℝ
  rate : Fin m → ℝ
  shape_pos : ∀ v, 0 < shape v
  rate_pos : ∀ v, 0 < rate v

variable {A : Type*} [Fintype A] [DecidableEq A] {T : Tree m}

abbrev Column (m : ℕ) (A : Type*) := Fin m → Option A

def IsMRCA (T : Tree m) (c : Column m A) (v : Fin m) : Prop :=
  (∃ w, (children T w).card = 0 ∧ c w ≠ none) ∧
  (∀ w, (children T w).card = 0 → c w ≠ none → ancestor T v w) ∧
  ∀ z, (∀ w, (children T w).card = 0 → c w ≠ none → ancestor T z w) → ancestor T z v

def survival (M : Model T A) (v : Fin m) : ℝ :=
  Real.exp (-M.deletion * T.length v)

def arrival (M : Model T A) (v : Fin m) : ℝ :=
  if v = T.root then 1 else (1 - survival M v) / M.deletion

def gapFuel (M : Model T A) : ℕ → Fin m → ℝ
  | 0, _ => 0
  | k + 1, v =>
      if (children T v).card = 0 then 0 else
        ∏ w ∈ children T v, (1 - survival M w + survival M w * gapFuel M k w)

def gap (M : Model T A) (v : Fin m) : ℝ := gapFuel M (m + 1) v

def visible (M : Model T A) (v : Fin m) : ℝ := arrival M v * (1 - gap M v)

def transfer (M : Model T A) (v : Fin m) : ℝ :=
  if v = T.root then 0 else
    survival M v * ∏ w ∈ (children T (T.parent v)).erase v,
      (1 - survival M w + survival M w * gap M w)

def incomingFuel (M : Model T A) (r : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0, _ => 0
  | k + 1, v =>
      if v = T.root then r v else
        arrival M v * r v + transfer M v * incomingFuel M r k (T.parent v)

def incoming (M : Model T A) (r : Fin m → ℝ) (v : Fin m) : ℝ :=
  incomingFuel M r (m + 1) v

def transition (M : Model T A) (v : Fin m) : Option A → Option A → ℝ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 1 - survival M v
  | some a, some b => survival M v * M.subst v a b

def prune (M : Model T A) (c : Column m A) : ℕ → Fin m → Option A → ℝ
  | 0, _, _ => 0
  | k + 1, v, a =>
      if (children T v).card = 0 then (if c v = a then 1 else 0) else
        ∏ w ∈ children T v, ∑ b : Option A, transition M w a b * prune M c k w b

def factor (M : Model T A) (c : Column m A) (v : Fin m) : ℝ :=
  ∑ a, M.pi a * prune M c (m + 1) v (some a)

def markWeight (M : Model T A) (c : Column m A) (v : Fin m) : ℝ :=
  if ∀ w, (children T w).card = 0 → ¬ ancestor T v w → c w = none then factor M c v else 0

def markIntensity (M : Model T A) (r : Fin m → ℝ) (c : Column m A) : ℝ :=
  ∑ v, arrival M v * r v * markWeight M c v

def totalIntensity (M : Model T A) (r : Fin m → ℝ) : ℝ := ∑ v, visible M v * r v

def likelihood (M : Model T A) (r : Fin m → ℝ) (cs : List (Column m A)) : ℝ :=
  Real.exp (-totalIntensity M r) / (cs.length.factorial : ℝ) *
    (cs.map (markIntensity M r)).prod

def gammaLaw (P : Prior m) (u : Fin m → ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun v => gammaMeasure (P.shape v) (P.rate v + u v))

def marginal (M : Model T A) (P : Prior m) (cs : List (Column m A)) : ℝ :=
  ∫ r, likelihood M r cs ∂(gammaLaw P (fun _ => 0))

def tilt (M : Model T A) (P : Prior m) : ℝ :=
  ∏ v, Real.rpow (P.rate v / (P.rate v + visible M v)) (P.shape v)

def rising (a : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (a + (j : ℝ))

def shiftedMoment (M : Model T A) (P : Prior m) (v : Fin m) (k : ℕ) : ℝ :=
  (arrival M v) ^ k * rising (P.shape v) k / (P.rate v + visible M v) ^ k

def transform (M : Model T A) (P : Prior m) (v : Fin m)
    (H : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ H.support, ∑ j ∈ Finset.range (k + 1),
    Polynomial.monomial j
      (H.coeff k * (k.choose j : ℝ) * (transfer M v) ^ j * shiftedMoment M P v (k - j))

def messageFuel (M : Model T A) (P : Prior m) (n : Fin m → ℕ) :
    ℕ → Fin m → Polynomial ℝ
  | 0, _ => 1
  | k + 1, v => transform M P v
      (Polynomial.X ^ n v * ∏ w ∈ children T v, messageFuel M P n k w)

def message (M : Model T A) (P : Prior m) (n : Fin m → ℕ) (v : Fin m) : Polynomial ℝ :=
  messageFuel M P n (m + 1) v

def countAt {m : ℕ} (locations : List (Fin m)) (v : Fin m) : ℕ :=
  (locations.filter (fun w => decide (w = v))).length

def sameMRCA (cs : List (Column m A)) (locations : List (Fin m)) (T : Tree m) : Prop :=
  cs.Forall₂ (fun c v => IsMRCA T c v) locations

def marginalFormula (M : Model T A) (P : Prior m)
    (cs : List (Column m A)) (locations : List (Fin m)) : ℝ :=
  tilt M P / (cs.length.factorial : ℝ) *
    ((cs.zip locations).map (fun cv => factor M cv.1 cv.2)).prod *
    (message M P (countAt locations) T.root).eval 0

def blockStep (block : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | j + 1, i => ∑ h ∈ Finset.range (i + 1), blockStep block j h * block j h i

def endpointSum (block : ℕ → ℕ → ℕ → ℝ) (k n : ℕ) : ℝ := by
  classical
  exact ∑ b ∈ (Finset.univ : Finset (Fin (k + 1) → Fin (n + 1))).filter
      (fun b => Monotone b ∧ (b 0).val = 0 ∧ (b (Fin.last k)).val = n),
    ∏ j : Fin k, block j.val (b j.castSucc).val (b j.succ).val

end
end GammaCoxPIP
