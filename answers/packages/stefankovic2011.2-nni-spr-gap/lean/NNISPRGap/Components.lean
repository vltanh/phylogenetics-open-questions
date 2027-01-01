module

public import NNISPRGap.Specification
public import NNISPRGap.Pendant

@[expose] public noncomputable section

namespace NNISPRGap

private def observedClasses : Classes Observed Split where
  o := 0
  A := group5
  w i := (halfUnits i : ℝ) / 2
  range i := by
    have h : (halfUnits i : ℝ) ≤ 3 := by exact_mod_cast signals_valid.2.2 i
    exact ⟨by positivity, by linarith only [h]⟩
  excl := group5_excludes
  disj := group5_disjoint

private def rowComponent (x : Row) (labels : Branch → Split) (lengths : Branch → ℝ)
    (hl : ∀ e, lengths e ∈ Set.Icc (1:ℝ) 3)
    (hs : ∀ e, columns x e = signal (labels e)) : Component Branch observedClasses where
  f := report5 x
  coeff := lengths
  label := labels
  range := hl
  distinct := by
    intro i j hij
    apply (columns_valid x).2
    rw [hs i, hs j, hij]
  constant := report_zero x
  single := by
    intro z e h
    obtain ⟨ht, hz⟩ := single_pulse h
    refine ⟨z e, ht, ?_⟩
    calc
      report5 x z = report5 x (pulse e (z e)) := congrArg (report5 x) hz
      _ = pattern (signal (labels e)) (z e) := by rw [report_pulse, hs e]

theorem five_sources : ∃ (D : Classes Observed Split) (S U : Component Branch D),
    fiveClasses D ∧ specified S 9 leftLabels leftLengths ∧
    specified U 7 rightLabels rightLengths := by
  have hl : ∀ e, leftLengths e ∈ Set.Icc (1:ℝ) 3 := by
    intro e
    fin_cases e <;> norm_num [leftLengths]
  have hr : ∀ e, rightLengths e ∈ Set.Icc (1:ℝ) 3 := by
    intro e
    fin_cases e <;> norm_num [rightLengths]
  let S := rowComponent 9 leftLabels leftLengths hl (by decide)
  let U := rowComponent 7 rightLabels rightLengths hr (by decide)
  exact ⟨observedClasses, S, U, ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end NNISPRGap
