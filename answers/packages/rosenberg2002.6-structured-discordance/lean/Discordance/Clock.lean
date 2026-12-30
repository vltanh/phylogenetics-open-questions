module

public import Discordance.ClockDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {S Y : Type*} [Fintype S]

lemma clock_minimum {A : S → S → ℝ} (ha : ∀ i j, 0 ≤ A i j) {s : ℝ} (hs : 0 < s)
    (f : S → ℝ) (hf : ∀ i, 0 ≤ clockMap A s f i) : ∀ i, 0 ≤ f i := by
  intro i
  obtain ⟨k, _, hmin⟩ := exists_min_image univ f ⟨i, mem_univ i⟩
  have hd : 0 ≤ drift A f k := sum_nonneg fun j hj =>
    mul_nonneg (ha _ _) (sub_nonneg.mpr (hmin _ hj))
  have hm : 0 ≤ s * f k - drift A f k := hf k
  exact (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * f k) hs).trans (hmin i (mem_univ i))

lemma clock_injective {A : S → S → ℝ} (ha : ∀ i j, 0 ≤ A i j) {s : ℝ} (hs : 0 < s) :
    Function.Injective (clockMap A s) := by
  intro f g he
  have hfg := clock_minimum ha hs (f - g) (by simp [he])
  have hgf := clock_minimum ha hs (g - f) (by simp [he])
  exact funext fun i => le_antisymm (sub_nonneg.mp (hgf i)) (sub_nonneg.mp (hfg i))

/-- `thm:clock` There is a unique solution of the competing rate equations. -/
theorem clock_equation (A : S → S → ℝ) (ha : ∀ i j, 0 ≤ A i j) (s : ℝ) (hs : 0 < s)
    (f u : S → ℝ) : clockMap A s u = s • f ↔ u = clockValue A s f := by
  have hi := clock_injective ha hs
  have he := LinearMap.injective_iff_surjective.mp hi (s • f)
  have hc : clockMap A s (clockValue A s f) = s • f := by
    rw [clockValue, dite_eq_left he]
    exact he.choose_spec
  exact ⟨fun h => hi (h.trans hc.symm), fun h => h.symm ▸ hc⟩

lemma clock_formula {A : S → S → ℝ} (ha : ∀ i j, 0 ≤ A i j) {s : ℝ} (hs : 0 < s)
    (f : S → ℝ) :
    drift A (clockValue A s f) = s • clockValue A s f - s • f := by
  have he : s • clockValue A s f - drift A (clockValue A s f) = s • f :=
    (clock_equation A ha s hs f _).mpr rfl
  rw [← he, sub_sub_cancel]

lemma drift_constant (A : S → S → ℝ) : drift A 1 = 0 := by ext; simp [drift]

variable [Fintype Y]

/-- `thm:clock` The stopped process preserves normalized reporting laws. -/
theorem clock_law (A : S → S → ℝ) (ha : ∀ i j, 0 ≤ A i j) (p : S → ℝ) (hp : probLaw p)
    (s : ℝ) (hs : 0 < s) (f : Y → S → ℝ) (hf : ∀ i, probLaw (fun y => f y i)) :
    probLaw fun y => clockCurve A p (f y) s := by
  have he (y) := (clock_equation A ha s hs (f y) _).mpr rfl
  have hsum : ∑ y, f y = 1 := by ext i; rw [Finset.sum_apply i univ f]; exact (hf i).2
  have hunit : ∑ y, clockValue A s (f y) = 1 := by
    apply clock_injective ha hs
    rw [map_sum]
    simp only [he, ← smul_sum, hsum]
    simp [clockMap, drift_constant]
  refine ⟨fun y => ?_, ?_⟩
  · have h := clock_minimum ha hs (clockValue A s (f y)) (fun i => by
      rw [he]
      exact mul_nonneg hs.le ((hf i).1 y))
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (h i)
  · simp only [clockCurve, ← map_sum, hunit]
    simpa [mean] using hp.2

end Discordance.Proof
