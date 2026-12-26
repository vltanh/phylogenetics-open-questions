module

public import Mathlib

@[expose] public section

noncomputable section

open scoped BigOperators

namespace YangExactTriplesChallenge

abbrev Cherry := Fin 3
abbrev Counts := Cherry → ℕ
abbrev Labels (m : ℕ) := Fin m → Cherry

structure SitePoint where
  const : ℝ
  favored : ℝ
  other : ℝ

def inTriangle (p : SitePoint) : Prop :=
  0 ≤ p.other ∧ p.other ≤ p.favored ∧ p.favored ≤ p.const ∧
    p.const + p.favored + 2 * p.other = 1

def chart (x y : ℝ) : SitePoint :=
  ⟨(1 + x + 2 * y) / 4, (1 + x - 2 * y) / 4, (1 - x) / 4⟩

def siteProb (p : SitePoint) (i j : Cherry) : ℝ :=
  if i = j then p.favored else p.other

def score (n₀ m h : ℕ) (p : SitePoint) : ℝ :=
  p.const ^ n₀ * p.favored ^ h * p.other ^ (m - h)

noncomputable def starPoint (n₀ m : ℕ) : SitePoint :=
  let a := max (1 / 4 : ℝ) ((n₀ : ℝ) / (n₀ + m))
  ⟨a, (1 - a) / 3, (1 - a) / 3⟩

noncomputable def crossZero (n₀ m h : ℕ) : SitePoint :=
  let b := max (1 / 4 : ℝ) (((n₀ : ℝ) + h) / (2 * (n₀ + m)))
  ⟨b, b, 1 / 2 - b⟩

noncomputable def otherZero (n₀ m : ℕ) : SitePoint :=
  let d := max (1 / 2 : ℝ) ((n₀ : ℝ) / (n₀ + m))
  ⟨d, 1 - d, 0⟩

noncomputable def empirical (n₀ m h : ℕ) : SitePoint :=
  ⟨(n₀ : ℝ) / (n₀ + m), (h : ℝ) / (n₀ + m),
    ((m - h : ℕ) : ℝ) / (2 * (n₀ + m))⟩

noncomputable def starProfile (n₀ m : ℕ) : ℝ :=
  score n₀ m 0 (starPoint n₀ m)

noncomputable def exactProfile (n₀ m h : ℕ) : ℝ := by
  classical
  let interior := empirical n₀ m h
  exact max (starProfile n₀ m)
    (max (score n₀ m h (crossZero n₀ m h))
      (max (score n₀ m h (otherZero n₀ m))
        (if inTriangle interior then score n₀ m h interior else 0)))

def total (n : Counts) : ℕ :=
  ∑ j, n j

def maxCherry (n : Counts) : ℕ :=
  max (n 0) (max (n 1) (n 2))

def countOn {m : ℕ} (w : Labels m) : Counts :=
  fun i => (Finset.univ.filter (fun k => w k = i)).card

noncomputable def ratio (n₀ : ℕ) (h : Option Cherry) (n : Counts) : ℝ :=
  exactProfile n₀ (total n) (maxCherry n) /
    (match h with
      | none => starProfile n₀ (total n)
      | some i => exactProfile n₀ (total n) (n i))

def cherryProb (u : ℝ) (i j : Cherry) : ℝ :=
  if i = j then u else (1 - u) / 2

def wordWeight {m : ℕ} (u : ℝ) (i : Cherry) (w : Labels m) : ℝ :=
  ∏ k, cherryProb u i (w k)

noncomputable def conditionalTail (n₀ m : ℕ) (i : Cherry) (u : ℝ)
    (h : Option Cherry) (threshold : ℝ) : ℝ := by
  classical
  exact ∑ w : Labels m,
    if threshold ≤ ratio n₀ h (countOn w) then wordWeight u i w else 0

noncomputable def pValue (n₀ : ℕ) (h : Option Cherry) (n : Counts) : ℝ :=
  conditionalTail n₀ (total n) 0 (1 / 3) h (ratio n₀ h n)

noncomputable def rejectMass (n₀ m : ℕ) (i : Cherry) (u : ℝ)
    (h : Option Cherry) (α : ℝ) : ℝ := by
  classical
  exact ∑ w : Labels m,
    if pValue n₀ h (countOn w) ≤ α then wordWeight u i w else 0

def pooledMultiplicity (n : Counts) : ℝ :=
  (Nat.factorial (total n) : ℝ) / (∏ j, (Nat.factorial (n j) : ℝ))

def conditionalCountsMass (n : Counts) (u : ℝ) (i : Cherry) : ℝ :=
  pooledMultiplicity n * ∏ j, (cherryProb u i j) ^ n j

def groupedCountsMass (n₀ : ℕ) (n : Counts) (p : SitePoint) (i : Cherry) : ℝ :=
  (Nat.choose (n₀ + total n) (total n) : ℝ) *
    pooledMultiplicity n * p.const ^ n₀ * ∏ j, (siteProb p i j) ^ n j

def binomialTail (s r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (s + 1), if r ≤ k then Nat.choose s k else 0

def rivalCount (s r : ℕ) : ℕ :=
  if 2 * r ≤ s + 1 then 2 ^ s else 2 * binomialTail s r

noncomputable def acceptedRows (n₀ m : ℕ) (h : Option Cherry) (t : ℝ) : ℕ := by
  classical
  exact ∑ a ∈ Finset.range (m + 1),
    (Nat.choose m a) *
      ∑ b ∈ Finset.range (m - a + 1),
        if t ≤ ratio n₀ h ![a, b, m - a - b] then Nat.choose (m - a) b else 0

end YangExactTriplesChallenge
