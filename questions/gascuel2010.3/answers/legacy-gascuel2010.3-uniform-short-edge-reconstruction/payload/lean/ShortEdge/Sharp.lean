import ShortEdge.Barrier

namespace ShortEdge

open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem fitch_singletons_eq_iff (a b s : A) :
    fitch ({a} : Finset A) {b} = {s} ↔ a = s ∧ b = s := by
  by_cases hab : a = b
  · subst b
    simp [fitch]
  · have hint : ({a} : Finset A) ∩ {b} = ∅ := by
      exact singleton_inter_of_notMem (by simpa using hab)
    rw [fitch, if_pos hint]
    constructor
    · intro h
      have ha : a ∈ ({s} : Finset A) := by rw [← h]; simp
      have hb : b ∈ ({s} : Finset A) := by rw [← h]; simp
      exact ⟨mem_singleton.mp ha, mem_singleton.mp hb⟩
    · rintro ⟨rfl, rfl⟩
      exact False.elim (hab rfl)

theorem cherry_singleton_probability (K L : Kernel A) (s : A) :
    probability (rootLaw (.fork K L .leaf .leaf) s) (fun S => S = {s}) =
      (K s).weight s * (L s).weight s := by
  simp only [probability, rootLaw, mergeLaw, edgeLaw, expectation_bind,
    expectation_pure]
  have hid : (fun a => expectation (L s) (fun b =>
      indicator (fitch ({a} : Finset A) {b} = {s}))) =
      (fun a => if a = s then (L s).weight s else 0) := by
    funext a
    simp only [fitch_singletons_eq_iff]
    by_cases ha : a = s
    · simp [ha, expectation, indicator]
    · simp [ha, expectation, indicator]
  rw [hid]
  simp [expectation]

theorem cherry_failure (K L : Kernel A) (s : A) :
    failure (rootLaw (.fork K L .leaf .leaf) s) s =
      1 - (K s).weight s * (L s).weight s := by
  have h := cherry_singleton_probability K L s
  rw [singleton_probability] at h
  linarith

theorem cherry_quadratic (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    failure (rootLaw (.fork K L .leaf .leaf) s) s = 2 * p - p ^ 2 := by
  rw [cherry_failure, hK, hL]
  ring

theorem coefficient_two_sharp (a ε : ℝ) (ha : a < 2) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < failure (rootLaw T false) false := by
  let p : ℝ := min ((2 - a) / 2) (min (ε / 2) (1 / 32))
  have hp0 : 0 < p := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hp16 : p ≤ 1 / 16 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
  have hpε : p < ε :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hp1 : p ≤ 1 := by linarith
  have hpA : p ≤ (2 - a) / 2 := min_le_left _ _
  let K := binaryChannel p hp0.le hp1
  let T : Tree Bool := .fork K K .leaf .leaf
  have hK : ChannelBound p K := by
    intro b
    simp [K, binaryChannel]
  have hT : SmallEdges p T := ⟨hK, hK, trivial, trivial⟩
  have hch : failure (rootLaw T false) false = 2 * p - p ^ 2 := by
    apply cherry_quadratic K K false p <;> simp [K, binaryChannel]
  refine ⟨p, hp0, hpε, hp16, T, hT, ?_⟩
  rw [hch]
  have hpos : 0 < 2 - a - p := by linarith
  have hmul := mul_pos hp0 hpos
  nlinarith

end

end ShortEdge
