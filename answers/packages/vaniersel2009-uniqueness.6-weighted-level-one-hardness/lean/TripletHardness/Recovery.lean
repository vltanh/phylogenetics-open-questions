module

public import TripletHardness.UnweightedMain

@[expose] public section

namespace TripletHardness.Unweighted

/-- The global anchor in a cherry identifies each private pair. -/
theorem recover_private {n m : ℕ} (A : Arcs n m) (p q : Leaf n m) :
    (({.a, p}, q) ∈ inputTriplets A ∧ q ≠ .c) ↔
    ∃ e : Fin m, p = .b e ∧ q = .z e := by
  constructor
  · rintro ⟨h, hq⟩
    rcases Finset.mem_image.mp h with ⟨⟨e, i⟩, _, hi⟩
    refine ⟨e, ?_⟩
    fin_cases i <;> simp_all [observation, unordered_pair_eq]
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨Finset.mem_image.mpr ⟨(e, 0), Finset.mem_univ _, rfl⟩, by simp⟩

/-- The unique partner outside the anchors and private pair identifies the head. -/
theorem recover_arc {n m : ℕ} (A : Arcs n m) (e : Fin m) (p q : Leaf n m) :
    (({.z e, p}, q) ∈ inputTriplets A ∧ p ≠ .a ∧ p ≠ .c ∧ p ≠ .b e) ↔
    p = .var (A.head e) ∧ q = .var (A.tail e) := by
  constructor
  · rintro ⟨h, ha, hc, hb⟩
    rcases Finset.mem_image.mp h with ⟨⟨f, i⟩, _, hi⟩
    fin_cases i <;> simp_all [observation, unordered_pair_eq] <;> aesop
  · rintro ⟨rfl, rfl⟩
    exact ⟨Finset.mem_image.mpr ⟨(e, 8), Finset.mem_univ _, rfl⟩, by simp⟩

/-- Relative error amplification when a source order keeps at least two thirds. -/
theorem oriented_transfer {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r₀ : Fin n → ℕ) (h₀ : 2 * (m : ℚ) ≤ 3 * sourceScore A r₀)
    (N : GallCode (Leaf n m)) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A N) :
    (26 / 27 : ℚ) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A (canonicalCode r₀) ∧
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      (1 - 13 * ε) * sourceOpt A ≤ sourceScore A r := by
  have hmax := sourceScore_le_opt A r₀
  have hbound := sourceOpt_le_mass A
  have hratio : 8 * (m : ℚ) + sourceOpt A ≤ 13 * sourceOpt A := by linarith
  constructor
  · rw [canonical_score hA]
    linarith
  · rcases input_repair hA N with ⟨r, hi, h⟩
    have := mul_le_mul_of_nonneg_left hratio hε
    exact ⟨r, hi, by nlinarith⟩

/-- Taking the better of repair and a known order caps relative error. -/
theorem better_order {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r₀ : Fin n → ℕ) (hi : Function.Injective r₀)
    (h₀ : 2 * (m : ℚ) ≤ 3 * sourceScore A r₀)
    (N : GallCode (Leaf n m)) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A N) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      (1 - ε) * sourceOpt A ≤ (1 + 12 * ε) * sourceScore A r := by
  rcases input_repair hA N with ⟨r, hr, h⟩
  have := mul_le_mul_of_nonneg_left h₀ hε
  rcases le_total (sourceScore A r) (sourceScore A r₀) with hle | hle
  · exact ⟨r₀, hi, by nlinarith⟩
  · have := mul_le_mul_of_nonneg_left (h₀.trans (by linarith : 3 * sourceScore A r₀ ≤
        3 * sourceScore A r)) hε
    exact ⟨r, hr, by nlinarith⟩

/-- The source approximation guarantee on degree-three instances. -/
theorem degree_approximation {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r : Fin n → ℕ) (h : 11 * sourceOpt A ≤ 12 * sourceScore A r) :
    (107 / 108 : ℚ) * (8 * (m : ℚ) + sourceOpt A) ≤
      inputScore A (canonicalCode r) := by
  rw [canonical_score hA]
  linarith [sourceOpt_le_mass A]

end TripletHardness.Unweighted
