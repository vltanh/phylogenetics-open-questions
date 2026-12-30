import Mathlib

namespace MidnightRegister

open scoped BigOperators

abbrev RowPair (r : ℕ) := Fin r × Fin r
abbrev Label (r : ℕ) := RowPair r × (ℕ × ℕ)
abbrev Prediction (r : ℕ) := Finset (Label r)

def rowLength (m k i : ℕ) : ℕ := m + i * (k - 1)

def rowPairs (r : ℕ) : Finset (RowPair r) :=
  Finset.univ.filter fun p => p.1 < p.2

def coreIndex {r m k : ℕ} (i : Fin r) (j : Fin k) (t : Fin m) :
    Fin (rowLength m k i.val) :=
  ⟨i.val * j.val + t.val, by
    have hj : j.val ≤ k - 1 := by
      have hj' := j.isLt
      omega
    have ht := t.isLt
    have hp := Nat.mul_le_mul_left i.val hj
    unfold rowLength
    omega⟩

def reference {r k : ℕ} (m : ℕ) (j : Fin k) : Prediction r :=
  ((rowPairs r).product (Finset.univ : Finset (Fin m))).image fun p =>
    (p.1, ((coreIndex p.1.1 j p.2).val, (coreIndex p.1.2 j p.2).val))

def capacity (r m k : ℕ) : ℕ :=
  ∑ p ∈ rowPairs r, rowLength m k p.1.val

def admissible {r : ℕ} (m k : ℕ) (P : Prediction r) : Prop :=
  (∀ p ∈ P, p.1 ∈ rowPairs r) ∧
    ∀ rows ∈ rowPairs r, (P.filter fun p => p.1 = rows).card ≤
      rowLength m k rows.1.val

def «recall» {r k : ℕ} (m : ℕ) (P : Prediction r) (j : Fin k) : ℚ :=
  ((P ∩ reference m j).card : ℚ) / ((m * (r.choose 2) : ℕ) : ℚ)

def gamma (r m k : ℕ) : ℚ :=
  (capacity r m k : ℚ) / ((m * (r.choose 2) : ℕ) : ℚ)

def posteriorRecall {r k : ℕ} (m : ℕ) (posterior : Fin k → ℚ)
    (P : Prediction r) : ℚ :=
  ∑ j : Fin k, posterior j * «recall» m P j

abbrev Column (a r : ℕ) := Fin r → Fin a
abbrev Observation (a r m k : ℕ) := (i : Fin r) → Fin (rowLength m k i.val) → Fin a

def emission {a : ℕ} (ε : ℚ) (z x : Fin a) : ℚ :=
  (1 - ε) / (a : ℚ) + (if z = x then ε else 0)

noncomputable def columnLaw {a r : ℕ} (ε : ℚ) (x : Column a r) : ℚ :=
  (∑ z : Fin a, ∏ i : Fin r, emission ε z (x i)) / (a : ℚ)

def columnNull (a r : ℕ) : ℚ := 1 / (a : ℚ)^r

def secondMoment (a r : ℕ) (ε : ℚ) : ℚ :=
  ((1 + ((a : ℚ) - 1) * ε^2)^r + ((a : ℚ) - 1) * (1 - ε^2)^r) / (a : ℚ)

def observedCore {a r m k : ℕ} (x : Observation a r m k) (j : Fin k)
    (t : Fin m) : Column a r := fun i => x i (coreIndex i j t)

def totalLength (r m k : ℕ) : ℕ :=
  ∑ i : Fin r, rowLength m k i.val

noncomputable def likelihood {a r m k : ℕ} (ε : ℚ)
    (x : Observation a r m k) (j : Fin k) : ℚ :=
  (∏ t : Fin m, columnLaw ε (observedCore x j t)) /
    (a : ℚ)^(totalLength r m k - r * m)

def allNull (a r m k : ℕ) : ℚ := 1 / (a : ℚ)^(totalLength r m k)

noncomputable def alignedEqualities {a r m k : ℕ} (x : Observation a r m k)
    (j : Fin k) (i l : Fin r) : ℕ :=
  (Finset.univ.filter fun t : Fin m => observedCore x j t i = observedCore x j t l).card

def matchProbability (a : ℕ) (ε : ℚ) : ℚ :=
  (1 + ((a : ℚ) - 1) * ε^2) / (a : ℚ)

def tail (m h : ℕ) (p : ℚ) : ℚ :=
  ∑ n ∈ Finset.Icc h m, (m.choose n : ℚ) * p^n * (1 - p)^(m - n)

def lowIdentity {a r m k : ℕ} (x : Observation a r m k) (j : Fin k) : Prop :=
  ∀ i l : Fin r, i < l → 20 * alignedEqualities x j i l < 3 * m

def failureBound (a r m : ℕ) (ε : ℚ) : ℚ :=
  (r.choose 2 : ℚ) * tail m ((3 * m + 19) / 20) (matchProbability a ε)

noncomputable def jointMean {a r m k : ℕ} (ε : ℚ)
    (f : Observation a r m k → Fin k → ℚ) : ℚ :=
  (∑ j : Fin k, ∑ x : Observation a r m k, likelihood ε x j * f x j) / (k : ℚ)

noncomputable def conditionalRecall {a r m k : ℕ} (ε : ℚ)
    (propose : Observation a r m k → Prediction r) : ℚ := by
  classical
  exact jointMean ε (fun x j => if lowIdentity x j then «recall» m (propose x) j else 0) /
    jointMean (a := a) (r := r) (m := m) (k := k) ε (fun x j => if lowIdentity x j then 1 else 0)

end MidnightRegister
