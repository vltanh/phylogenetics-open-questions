import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace ContactFrontiers

noncomputable section

abbrev Contact := ℕ → ℕ → ℝ
abbrev Match := ℕ × ℕ
abbrev Matching := Finset Match

def Live (length : ℕ) (a : Contact) («prefix» u : ℕ) : Prop :=
  u < «prefix» ∧ ∃ endpoint, «prefix» ≤ endpoint ∧ endpoint < length ∧ a u endpoint ≠ 0

noncomputable def liveSet (length : ℕ) (a : Contact) («prefix» : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range «prefix»).filter (Live length a «prefix»)

noncomputable def memory (m n : ℕ) (a b : Contact) (i j : ℕ) (P : Matching) :
    Matching := by
  classical
  exact P.filter (fun p => Live m a i p.1 ∧ Live n b j p.2)

def Increasing {A B : Type} [LT A] [LT B] (P : Finset (A × B)) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u.1 < v.1 ∧ u.2 < v.2) ∨ (v.1 < u.1 ∧ v.2 < u.2)

def Past (i j : ℕ) (P : Matching) : Prop :=
  ∀ p ∈ P, p.1 < i ∧ p.2 < j

def newReward (a b : Contact) (i j : ℕ) (P : Matching) : ℝ :=
  ∑ p ∈ P, a p.1 i * b p.2 j

noncomputable def contactScore (a b : Contact) (P : Matching) : ℝ := by
  classical
  exact ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p.1 < q.1 ∧ p.2 < q.2),
    a p.1 q.1 * b p.2 q.2

def ValidEdges (length : ℕ) (E : Finset Match) : Prop :=
  ∀ p ∈ E, p.1 < p.2 ∧ p.2 < length

def WidthAtMost (length : ℕ) (a : Contact) (w : ℕ) : Prop :=
  ∀ i ≤ length, (liveSet length a i).card ≤ w

def restrictContacts (a : Contact) (E : Finset Match) : Contact :=
  fun i j => if (i,j) ∈ E then a i j else 0

def omittedWeight (a : Contact) (full keep : Finset Match) : ℝ :=
  ∑ p ∈ full \ keep, a p.1 p.2

def weightOf (a : Contact) (edges : Finset Match) : ℝ :=
  ∑ p ∈ edges, a p.1 p.2

/-- The left-closed edge family obtained by retaining each selected prefix of contacts. -/
def atCutoffs (E : Finset Match) (cutoff : ℕ → ℕ) : Finset Match :=
  E.filter (fun p => p.2 ≤ cutoff p.1)

def WidthFeasibleCutoffs (length : ℕ) (a : Contact) (E : Finset Match)
    (w : ℕ) (cutoff : ℕ → ℕ) : Prop :=
  WidthAtMost length (restrictContacts a (atCutoffs E cutoff)) w

end

end ContactFrontiers
