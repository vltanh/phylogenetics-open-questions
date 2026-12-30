module

public import AugistLikelihood.Projective

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace AugistLikelihood

variable {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]

omit [Nonempty C] in
private lemma same_peak (a b : C → ℝ) (h : winningTopologies id a = winningTopologies id b)
    (i : C) (hi : a i = scorePeak a) : b i = scorePeak b := by
  have hx : i ∈ winningTopologies id a := by simp [winningTopologies, hi]
  rw [h] at hx
  simpa [winningTopologies] using hx

private lemma ratio (a b : C → ℝ) (ha : ∀ i, 0 ≤ a i) (h : agrees a b)
    (i j : C) : a i * b j = a j * b i := by
  by_cases e : j = i
  · rw [e]
  let w : C → ℝ := fun k => if k = i then a j else if k = j then a i else 0
  have hw : ∀ k, 0 ≤ w k := by
    intro k
    unfold w
    split_ifs <;> simp [ha]
  have hu : scorePeak (multiply a w) ≤ a i * a j := by
    apply peak_le
    intro k
    unfold multiply w
    split
    next he => simp [he]
    split
    next he => simp [he,mul_comm]
    simp [mul_nonneg (ha _) (ha _)]
  have he : winningTopologies id (multiply a w) = winningTopologies id (multiply b w) :=
    (h w hw).2
  have hx := same_peak _ _ he i (le_antisymm (le_peak _ _) (by simpa [multiply,w] using hu))
  have hy := same_peak _ _ he j (le_antisymm (le_peak _ _) (by simpa [multiply,w,e,mul_comm] using hu))
  simpa [multiply,w,e,mul_comm] using hy.trans hx.symm

/-- `thm:minimal` Projective equality characterizes all future panel decisions including feasibility. -/
theorem minimalState (a b : C → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    normalize a = normalize b ↔ agrees a b := by
  constructor
  · intro he w hw
    have hn : normalize (multiply a w) = normalize (multiply b w) := by
      rw [← normalizeProduct a w ha hw, ← normalizeProduct b w hb hw, he]
    have hx := scaleWinners id (multiply a w) (fun i => mul_nonneg (ha i) (hw i))
    have hy := scaleWinners id (multiply b w) (fun i => mul_nonneg (hb i) (hw i))
    rw [hn] at hx
    exact ⟨hx.1.symm.trans hy.1,hx.2.symm.trans hy.2⟩
  intro h
  have hw := h (fun _ => 1) (fun _ => zero_le_one)
  unfold multiply at hw
  simp only [mul_one] at hw
  by_cases hp : 0 < scorePeak a
  · obtain ⟨i,hi⟩ := peak_witness a
    have hj := same_peak _ _ hw.2 i hi
    funext j
    apply (div_eq_div_iff hp.ne' (hw.1.mp hp).ne').mpr
    rw [← hi, ← hj, ← ratio a b ha h i j, mul_comm]
  rw [nonpositive_zero a ha hp, nonpositive_zero b hb (mt hw.1.mpr hp)]

end AugistLikelihood
