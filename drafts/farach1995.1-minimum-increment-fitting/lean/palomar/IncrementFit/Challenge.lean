import Mathlib

namespace IncrementFit

def shift {ι : Type*} (d : ι → ℝ) (c : ℝ) : ι → ℝ := fun i => d i + c

def Sym {ι : Type*} (d t : ι → ℝ) (r : ℝ) : Prop :=
  ∀ i, |t i - d i| ≤ r

def Inc {ι : Type*} (d t : ι → ℝ) (b : ℝ) : Prop :=
  ∀ i, d i ≤ t i ∧ t i ≤ d i + b

def ShiftClosed {ι : Type*} (A : Set (ι → ℝ)) : Prop :=
  ∀ t ∈ A, ∀ c : ℝ, 0 ≤ c → shift t c ∈ A

def pairDist {X : Type*} (q : X → X → ℝ) (p : X → ℝ)
    (i : {ij : X × X // ij.1 ≠ ij.2}) : ℝ :=
  q i.val.1 i.val.2 + p i.val.1 + p i.val.2

def pendantFamily {X : Type*} (Q : Set (X → X → ℝ)) :
    Set ({ij : X × X // ij.1 ≠ ij.2} → ℝ) :=
  {t | ∃ q ∈ Q, ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ t = pairDist q p}

-- Coordinates: 12, 34, 13, 24, 14, 23.
def quartetData (i : Fin 6) : ℝ := if i = 4 ∨ i = 5 then 3 else 2

def quartetFit (k : ℝ) (i : Fin 6) : ℝ :=
  if i = 2 ∨ i = 3 then 2 else 2 + k

def FourPoint (t : Fin 6 → ℝ) : Prop :=
  (t 0 + t 1 ≤ max (t 2 + t 3) (t 4 + t 5)) ∧
  (t 2 + t 3 ≤ max (t 0 + t 1) (t 4 + t 5)) ∧
  (t 4 + t 5 ≤ max (t 0 + t 1) (t 2 + t 3))

end IncrementFit

namespace IncrementFitChallenge
open IncrementFit

theorem centered {ι : Type*} (d t : ι → ℝ) (b : ℝ) :
    Inc d t b ↔ Sym (shift d (b / 2)) t (b / 2) := by
  sorry

theorem exact_feasibility {ι : Type*} (A : Set (ι → ℝ)) (d : ι → ℝ) (b : ℝ) :
    (∃ t ∈ A, Inc d t b) ↔
    (∃ t ∈ A, Sym (shift d (b / 2)) t (b / 2)) := by
  sorry

theorem reverse_threshold {ι : Type*} (d t : ι → ℝ) (e : ℝ) :
    Inc (shift d (-e)) t (2 * e) ↔ Sym d t e := by
  sorry

theorem pendant_closed {X : Type*} (Q : Set (X → X → ℝ)) :
    ShiftClosed (pendantFamily Q) := by
  sorry

theorem repair {ι : Type*} (d t : ι → ℝ) (c r : ℝ)
    (h : Sym (shift d c) t r) :
    Inc d (shift t (max 0 (r - c))) (max (c + r) (2 * r)) := by
  sorry

theorem budget_transfer {ι : Type*} (A : Set (ι → ℝ)) (hA : ShiftClosed A)
    (d t : ι → ℝ) (b ρ : ℝ) (hb : 0 ≤ b) (hρ : 1 ≤ ρ) (ht : t ∈ A)
    (h : Sym (shift d (b / 2)) t (ρ * b / 2)) :
    shift t (max 0 (ρ * b / 2 - b / 2)) ∈ A ∧
    Inc d (shift t (max 0 (ρ * b / 2 - b / 2))) (ρ * b) := by
  sorry

theorem symmetric_to_increment {ι : Type*} (A : Set (ι → ℝ)) (hA : ShiftClosed A)
    (d t : ι → ℝ) (e : ℝ) (he : 0 ≤ e) (ht : t ∈ A)
    (h : Sym d t e) : shift t e ∈ A ∧ Inc d (shift t e) (2 * e) := by
  sorry

theorem increment_to_symmetric {ι : Type*} (d t : ι → ℝ) (b : ℝ) (h : Inc d t b) :
    Sym d t b := by
  sorry

theorem sharp_quartet :
    (FourPoint (quartetFit (1 / 2)) ∧ Sym quartetData (quartetFit (1 / 2)) (1 / 2)) ∧
    (FourPoint (quartetFit 1) ∧ Inc quartetData (quartetFit 1) 1) ∧
    (∀ (t : Fin 6 → ℝ) (e : ℝ), FourPoint t → Sym quartetData t e → 1 / 2 ≤ e) ∧
    (∀ (t : Fin 6 → ℝ) (b : ℝ), FourPoint t → Inc quartetData t b → 1 ≤ b) := by
  sorry

end IncrementFitChallenge
