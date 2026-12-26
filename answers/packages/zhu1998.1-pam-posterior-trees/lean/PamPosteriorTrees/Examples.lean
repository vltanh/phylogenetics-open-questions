module

public import PamPosteriorTrees.Risk

public section

open scoped BigOperators

namespace PamPosteriorTrees

private theorem majority_point {K : Type*} [Fintype K] (val p : K → ℝ) (h : MassLaw p)
    (a : K) (_ha : (1/2 : ℝ) < p a) (y : ℝ) :
    (2 * p a - 1) * |y - val a| ≤
      (∑ x, p x * |y - val x|) - ∑ x, p x * |val a - val x| := by
  classical
  let s := (Finset.univ : Finset K).erase a
  have hmem : a ∈ (Finset.univ : Finset K) := Finset.mem_univ a
  have hweight : ∑ x ∈ s, p x = 1 - p a := by
    have he := Finset.sum_erase_add Finset.univ p hmem
    change (∑ x ∈ s, p x) + p a = _ at he
    rw [h.2] at he
    linarith
  have hterm (x : K) : p x * (-|y - val a|) ≤
      p x * |y - val x| - p x * |val a - val x| := by
    have habs : |val a - val x| ≤ |y - val a| + |y - val x| := by
      have heq : val a - val x = (val a - y) + (y - val x) := by ring
      rw [heq]
      simpa [abs_sub_comm (val a) y] using abs_add_le (val a - y) (y - val x)
    calc
      p x * (-|y - val a|) ≤ p x * (|y - val x| - |val a - val x|) :=
        mul_le_mul_of_nonneg_left (by linarith) (h.1 x)
      _ = _ := by ring
  have hs := Finset.sum_le_sum (s := s) fun x _ => hterm x
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hweight] at hs
  have hy := Finset.sum_erase_add Finset.univ (fun x => p x * |y - val x|) hmem
  have hd := Finset.sum_erase_add Finset.univ (fun x => p x * |val a - val x|) hmem
  change (∑ x ∈ s, p x * |y - val x|) + _ = _ at hy
  change (∑ x ∈ s, p x * |val a - val x|) + _ = _ at hd
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hd
  linarith

private theorem meanDemo_law (i : Fin 3) : MassLaw (meanDemoMarginal i) := by
  constructor
  · intro x
    unfold meanDemoMarginal
    apply Finset.sum_nonneg
    intro s _
    unfold meanDemoMass
    split <;> norm_num
  · fin_cases i <;> simp only [meanDemoMarginal, Finset.sum_filter, Fin.sum_univ_three] <;>
      norm_num [meanDemoAtom, meanDemoMass]

private theorem meanDemo_med (i : Fin 3) : (1/2 : ℝ) < meanDemoMarginal i (meanDemoAtom 1 i) := by
  fin_cases i <;> simp only [meanDemoMarginal, Finset.sum_filter, Fin.sum_univ_three] <;>
    norm_num [meanDemoAtom, meanDemoMass]

theorem mean_star_example :
    (∀ i, (∑ x, meanDemoMarginal i x * meanDemoVal x) = 108/5) ∧
    let d := fun pair : Fin 3 × Bool => meanDemoVal (meanDemoAtom 1 pair.1)
    let p := fun pair : Fin 3 × Bool => meanDemoMarginal pair.1
    (∀ pair, d pair = if pair.1 = 1 then 20 else 21) ∧
    ∀ y : (Fin 3 × Bool) → ℝ, y ≠ d →
      absoluteRisk meanDemoVal p (fun _ => 1) d <
      absoluteRisk meanDemoVal p (fun _ => 1) y := by
  constructor
  · intro i
    fin_cases i <;> simp only [meanDemoMarginal, Finset.sum_filter, Fin.sum_univ_three] <;>
      norm_num [meanDemoAtom, meanDemoMass, meanDemoVal]
  dsimp only
  constructor
  · rintro ⟨i, b⟩
    fin_cases i <;> norm_num [meanDemoVal, meanDemoAtom]
  · intro y hy
    classical
    let d (pair : Fin 3 × Bool) := meanDemoVal (meanDemoAtom 1 pair.1)
    let p (pair : Fin 3 × Bool) := meanDemoMarginal pair.1
    let contribution (a : Fin 3 × Bool) (t : ℝ) := ∑ x, p a x * |t - meanDemoVal x|
    let diff := fun a => contribution a (y a) - contribution a (d a)
    have hbound (a : Fin 3 × Bool) : (2 * p a (meanDemoAtom 1 a.1) - 1) * |y a - d a| ≤ diff a :=
      majority_point meanDemoVal (p a) (meanDemo_law a.1) (meanDemoAtom 1 a.1) (meanDemo_med a.1) (y a)
    have hcoef (a : Fin 3 × Bool) : 0 < 2 * p a (meanDemoAtom 1 a.1) - 1 := by
      have hp := meanDemo_med a.1
      change 0 < 2 * meanDemoMarginal a.1 (meanDemoAtom 1 a.1) - 1
      linarith
    have hpos (a : Fin 3 × Bool) : 0 ≤ diff a :=
      (mul_nonneg (hcoef a).le (abs_nonneg _)).trans (hbound a)
    have hsome : ∃ a, y a ≠ d a := by
      by_contra h
      push Not at h
      exact hy (funext h)
    obtain ⟨a, ha⟩ := hsome
    have hstrict : 0 < diff a :=
      (mul_pos (hcoef a) (abs_pos.mpr (sub_ne_zero.mpr ha))).trans_le (hbound a)
    have htot := Finset.sum_pos' (s := Finset.univ) (fun a _ => hpos a)
      ⟨a, Finset.mem_univ a, hstrict⟩
    dsimp only [diff] at htot
    rw [Finset.sum_sub_distrib, sub_pos] at htot
    unfold absoluteRisk
    simpa only [one_mul] using htot

end PamPosteriorTrees
