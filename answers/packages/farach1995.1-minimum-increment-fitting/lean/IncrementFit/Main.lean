import IncrementFit.Defs

namespace IncrementFit

theorem centered {ι : Type*} (d t : ι → ℝ) (b : ℝ) :
    Inc d t b ↔ Sym (shift d (b / 2)) t (b / 2) := by
  constructor
  · intro h i
    have hi := h i
    apply abs_le.mpr
    dsimp [shift]
    constructor <;> linarith [hi.1, hi.2]
  · intro h i
    have hi := abs_le.mp (h i)
    dsimp [shift] at hi
    constructor <;> linarith [hi.1, hi.2]

theorem exact_feasibility {ι : Type*} (A : Set (ι → ℝ)) (d : ι → ℝ) (b : ℝ) :
    (∃ t ∈ A, Inc d t b) ↔
    (∃ t ∈ A, Sym (shift d (b / 2)) t (b / 2)) := by
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (centered d t b).mp h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (centered d t b).mpr h⟩

theorem reverse_threshold {ι : Type*} (d t : ι → ℝ) (e : ℝ) :
    Inc (shift d (-e)) t (2 * e) ↔ Sym d t e := by
  constructor
  · intro h i
    have hi := h i
    dsimp [shift] at hi
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · intro h i
    have hi := abs_le.mp (h i)
    dsimp [shift]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

theorem pendant_closed {X : Type*} (Q : Set (X → X → ℝ)) :
    ShiftClosed (pendantFamily Q) := by
  intro t ht c hc
  change ∃ q ∈ Q, ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ t = pairDist q p at ht
  rcases ht with ⟨q, hq, p, hp, rfl⟩
  change ∃ q' ∈ Q, ∃ p' : X → ℝ,
    (∀ x, 0 ≤ p' x) ∧ shift (pairDist q p) c = pairDist q' p'
  refine ⟨q, hq, fun x => p x + c / 2, ?_, ?_⟩
  · intro x
    linarith [hp x]
  · funext i
    simp only [shift, pairDist]
    ring

theorem repair {ι : Type*} (d t : ι → ℝ) (c r : ℝ)
    (h : Sym (shift d c) t r) :
    Inc d (shift t (max 0 (r - c))) (max (c + r) (2 * r)) := by
  intro i
  have hi := abs_le.mp (h i)
  dsimp [shift] at hi ⊢
  have hl : r - c ≤ max 0 (r - c) := le_max_right _ _
  have h₁ : c + r ≤ max (c + r) (2 * r) := le_max_left _ _
  have h₂ : 2 * r ≤ max (c + r) (2 * r) := le_max_right _ _
  constructor
  · linarith [hi.1]
  · by_cases hrc : r ≤ c
    · rw [max_eq_left (sub_nonpos.mpr hrc)]
      linarith [hi.2]
    · rw [max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hrc)))]
      linarith [hi.2]

theorem budget_transfer {ι : Type*} (A : Set (ι → ℝ)) (hA : ShiftClosed A)
    (d t : ι → ℝ) (b ρ : ℝ) (hb : 0 ≤ b) (hρ : 1 ≤ ρ) (ht : t ∈ A)
    (h : Sym (shift d (b / 2)) t (ρ * b / 2)) :
    shift t (max 0 (ρ * b / 2 - b / 2)) ∈ A ∧
    Inc d (shift t (max 0 (ρ * b / 2 - b / 2))) (ρ * b) := by
  have hp : 0 ≤ (ρ - 1) * b := mul_nonneg (sub_nonneg.mpr hρ) hb
  have hlim : max (b / 2 + ρ * b / 2) (2 * (ρ * b / 2)) ≤ ρ * b := by
    apply max_le
    · nlinarith [hp]
    · linarith
  refine ⟨hA t ht _ (le_max_left _ _), ?_⟩
  intro i
  have hi := (repair d t (b / 2) (ρ * b / 2) h) i
  exact ⟨hi.1, by linarith [hi.2]⟩

theorem symmetric_to_increment {ι : Type*} (A : Set (ι → ℝ)) (hA : ShiftClosed A)
    (d t : ι → ℝ) (e : ℝ) (he : 0 ≤ e) (ht : t ∈ A)
    (h : Sym d t e) : shift t e ∈ A ∧ Inc d (shift t e) (2 * e) := by
  refine ⟨hA t ht e he, ?_⟩
  intro i
  have hi := abs_le.mp (h i)
  dsimp [shift]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

theorem increment_to_symmetric {ι : Type*} (d t : ι → ℝ) (b : ℝ) (h : Inc d t b) :
    Sym d t b := by
  intro i
  have hi := h i
  apply abs_le.mpr
  constructor <;> linarith [hi.1, hi.2]

theorem sharp_quartet :
    (FourPoint (quartetFit (1 / 2)) ∧ Sym quartetData (quartetFit (1 / 2)) (1 / 2)) ∧
    (FourPoint (quartetFit 1) ∧ Inc quartetData (quartetFit 1) 1) ∧
    (∀ (t : Fin 6 → ℝ) (e : ℝ), FourPoint t → Sym quartetData t e → 1 / 2 ≤ e) ∧
    (∀ (t : Fin 6 → ℝ) (b : ℝ), FourPoint t → Inc quartetData t b → 1 ≤ b) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [FourPoint, quartetFit, max_def]
  · intro i
    fin_cases i <;> norm_num [quartetData, quartetFit]
  · norm_num [FourPoint, quartetFit, max_def]
  · intro i
    fin_cases i <;> norm_num [quartetData, quartetFit]
  · intro t e ht h
    have h0 := (abs_le.mp (h 0)).2
    have h1 := (abs_le.mp (h 1)).2
    have h2 := (abs_le.mp (h 2)).2
    have h3 := (abs_le.mp (h 3)).2
    have h4 := (abs_le.mp (h 4)).1
    have h5 := (abs_le.mp (h 5)).1
    norm_num [quartetData] at h0 h1 h2 h3 h4 h5
    have hf := ht.2.2
    by_cases hh : t 0 + t 1 ≤ t 2 + t 3
    · rw [max_eq_right hh] at hf
      linarith
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hh))] at hf
      linarith
  · intro t b ht h
    have h0 := (h 0).2
    have h1 := (h 1).2
    have h2 := (h 2).2
    have h3 := (h 3).2
    have h4 := (h 4).1
    have h5 := (h 5).1
    norm_num [quartetData] at h0 h1 h2 h3 h4 h5
    have hf := ht.2.2
    by_cases hh : t 0 + t 1 ≤ t 2 + t 3
    · rw [max_eq_right hh] at hf
      linarith
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hh))] at hf
      linarith

end IncrementFit
