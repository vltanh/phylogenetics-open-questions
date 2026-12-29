import IncrementFit.Main

namespace IncrementFitChallenge
open IncrementFit

theorem centered {ι : Type*} (d t : ι → ℝ) (b : ℝ) :
    Inc d t b ↔ Sym (shift d (b / 2)) t (b / 2) := by
  exact IncrementFit.centered d t b

theorem exact_feasibility {ι : Type*} (A : Set (ι → ℝ)) (d : ι → ℝ) (b : ℝ) :
    (∃ t ∈ A, Inc d t b) ↔
    (∃ t ∈ A, Sym (shift d (b / 2)) t (b / 2)) := by
  exact IncrementFit.exact_feasibility A d b

theorem reverse_threshold {ι : Type*} (d t : ι → ℝ) (e : ℝ) :
    Inc (shift d (-e)) t (2 * e) ↔ Sym d t e := by
  exact IncrementFit.reverse_threshold d t e

theorem pendant_closed {X : Type*} (Q : Set (X → X → ℝ)) :
    ShiftClosed (pendantFamily Q) := by
  exact IncrementFit.pendant_closed Q

theorem repair {ι : Type*} (d t : ι → ℝ) (c r : ℝ)
    (h : Sym (shift d c) t r) :
    Inc d (shift t (max 0 (r - c))) (max (c + r) (2 * r)) := by
  exact IncrementFit.repair d t c r h

theorem budget_transfer {ι : Type*} (A : Set (ι → ℝ)) (hA : ShiftClosed A)
    (d t : ι → ℝ) (b ρ : ℝ) (hb : 0 ≤ b) (hρ : 1 ≤ ρ) (ht : t ∈ A)
    (h : Sym (shift d (b / 2)) t (ρ * b / 2)) :
    shift t (max 0 (ρ * b / 2 - b / 2)) ∈ A ∧
    Inc d (shift t (max 0 (ρ * b / 2 - b / 2))) (ρ * b) := by
  exact IncrementFit.budget_transfer A hA d t b ρ hb hρ ht h

theorem symmetric_to_increment {ι : Type*} (A : Set (ι → ℝ)) (hA : ShiftClosed A)
    (d t : ι → ℝ) (e : ℝ) (he : 0 ≤ e) (ht : t ∈ A)
    (h : Sym d t e) : shift t e ∈ A ∧ Inc d (shift t e) (2 * e) := by
  exact IncrementFit.symmetric_to_increment A hA d t e he ht h

theorem increment_to_symmetric {ι : Type*} (d t : ι → ℝ) (b : ℝ) (h : Inc d t b) :
    Sym d t b := by
  exact IncrementFit.increment_to_symmetric d t b h

theorem sharp_quartet :
    (FourPoint (quartetFit (1 / 2)) ∧ Sym quartetData (quartetFit (1 / 2)) (1 / 2)) ∧
    (FourPoint (quartetFit 1) ∧ Inc quartetData (quartetFit 1) 1) ∧
    (∀ (t : Fin 6 → ℝ) (e : ℝ), FourPoint t → Sym quartetData t e → 1 / 2 ≤ e) ∧
    (∀ (t : Fin 6 → ℝ) (b : ℝ), FourPoint t → Inc quartetData t b → 1 ≤ b) := by
  exact IncrementFit.sharp_quartet

end IncrementFitChallenge
