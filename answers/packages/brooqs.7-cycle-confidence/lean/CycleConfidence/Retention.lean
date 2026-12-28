module

public import CycleConfidence.Defs

public section

namespace CycleConfidence

theorem retained_cycle {d : ℕ} (law : QuartetLaw d) (c : Cycle d)
    (ev : Set (Comparison d)) (hmodel : CycleSigns law c) (hev : CorrectSigns law ev) :
    Retained c ev := by
  intro q
  constructor
  · intro hhybrid a ha hcert
    exact (not_lt_of_ge ((hmodel q).1 hhybrid a ha).le)
      (hev (q, crossing c q, a) hcert)
  · intro hhybrid a b hdistinct
    obtain ⟨heq, hmajor⟩ := (hmodel q).2 hhybrid a b hdistinct
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he
      exact (not_lt_of_ge hmajor.le) (hev (q, a, pathMajor c q) he)
    · intro he
      have hlt := hev (q, b, pathMajor c q) he
      change law q (pathMajor c q) < law q b at hlt
      rw [← heq] at hlt
      exact (not_lt_of_ge hmajor.le) hlt
    · intro he
      have hlt := hev (q, a, b) he
      change law q b < law q a at hlt
      rw [heq] at hlt
      exact (lt_irrefl _ hlt)
    · intro he
      have hlt := hev (q, b, a) he
      change law q a < law q b at hlt
      rw [heq] at hlt
      exact (lt_irrefl _ hlt)

private theorem among_splits (a b c : Split) (h : ThreeOnly a b c) (x : Split) :
    x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all [ThreeOnly]

private theorem other_splits (c : Split) : ∃ a b : Split, ThreeOnly a b c := by
  fin_cases c
  · exact ⟨1, 2, by unfold ThreeOnly; decide⟩
  · exact ⟨0, 2, by unfold ThreeOnly; decide⟩
  · exact ⟨0, 1, by unfold ThreeOnly; decide⟩

private theorem no_unique_minimum (p : Split → ℝ)
    (a b c : Split) (h : ThreeOnly a b c) (htie : p b = p c) (horder : p b ≤ p a)
    (winner₁ winner₂ least : Split) (hwin : ThreeOnly winner₁ winner₂ least)
    (h₁ : p least < p winner₁) (h₂ : p least < p winner₂) : False := by
  have must_be_major (x : Split) (hx : p b < p x) : x = a := by
    rcases among_splits a b c h x with rfl | rfl | rfl
    · rfl
    · exact False.elim (lt_irrefl _ hx)
    · exact False.elim ((not_lt_of_ge htie.ge) hx)
  have least_ge : p b ≤ p least := by
    rcases among_splits a b c h least with rfl | rfl | rfl
    · exact horder
    · rfl
    · exact htie.le
  exact hwin.1 ((must_be_major _ (least_ge.trans_lt h₁)).trans
    (must_be_major _ (least_ge.trans_lt h₂)).symm)

theorem retained_tree {d : ℕ} (law : QuartetLaw d) (ev : Set (Comparison d))
    (hmodel : TreeSigns law) (hev : CorrectSigns law ev) :
    TreeRetained ev := by
  rintro ⟨q, winner₁, winner₂, least, hwin, he₁, he₂⟩
  obtain ⟨a, b, c, h, htie, horder⟩ := hmodel q
  exact no_unique_minimum (law q) a b c h htie horder winner₁ winner₂ least hwin
    (hev (q, winner₁, least) he₁) (hev (q, winner₂, least) he₂)

theorem required_tests_exclude_tree {d : ℕ} (law : QuartetLaw d) (proposed : Cycle d)
    (panel : Finset (Quartet d)) (hpanel : panel.Nonempty)
    (htests : CorrectSigns law (RequiredTests proposed panel)) :
    ¬ TreeSigns law := by
  intro htree
  obtain ⟨q, hq⟩ := hpanel
  obtain ⟨winner₁, winner₂, hwin⟩ := other_splits (crossing proposed q)
  obtain ⟨a, b, c, h, htie, horder⟩ := htree q
  exact no_unique_minimum (law q) a b c h htie horder winner₁ winner₂ _ hwin
    (htests (q, winner₁, crossing proposed q) ⟨hq, hwin.2.1, rfl⟩)
    (htests (q, winner₂, crossing proposed q) ⟨hq, hwin.2.2, rfl⟩)

theorem required_tests_force_hybrid {d : ℕ} (law : QuartetLaw d) (actual proposed : Cycle d)
    (panel : Finset (Quartet d)) (hd : 5 ≤ d) (hpanel : SparsePanel proposed panel)
    (hactual : CycleSigns law actual) (htests : CorrectSigns law (RequiredTests proposed panel)) :
    actual.hybrid = proposed.hybrid := by
  apply hpanel.2.2.2 hd
  intro q hq
  by_contra hno
  obtain ⟨a, b, h⟩ := other_splits (pathMajor actual q)
  have hdifferent : ThreeOnly (pathMajor actual q) a b :=
    ⟨h.2.1.symm, h.2.2.symm, h.1⟩
  obtain ⟨htie, horder⟩ := (hactual q).2 hno a b hdifferent
  obtain ⟨winner₁, winner₂, hwin⟩ := other_splits (crossing proposed q)
  exact no_unique_minimum (law q) (pathMajor actual q) a b hdifferent htie horder.le
    winner₁ winner₂ _ hwin
    (htests (q, winner₁, crossing proposed q) ⟨hq, hwin.2.1, rfl⟩)
    (htests (q, winner₂, crossing proposed q) ⟨hq, hwin.2.2, rfl⟩)

end CycleConfidence
