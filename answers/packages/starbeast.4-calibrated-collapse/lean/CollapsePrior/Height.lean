module

public import CollapsePrior.Cuts

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace CollapsePrior

private def CutInterval (ε : ℝ) (cut : Bool) : Set ℝ :=
  if cut then Set.Ioi ε else Set.Iic ε

private theorem measure_cut_inter (law : Measure ℝ) (hproper : law (Set.Ici 0) = 1)
    [IsProbabilityMeasure law] (ε : ℝ) (b : Bool) (E : Set ℝ) :
    law (E ∩ CutInterval ε b) = law (E ∩ AllowedInterval ε b) := by
  have ha : ∀ᵐ x ∂law, 0 ≤ x := by
    rw [ae_iff_measure_eq measurableSet_Ici.nullMeasurableSet]
    exact hproper.trans (measure_univ.symm)
  apply measure_congr
  filter_upwards [ha] with x hx
  cases b <;> simp [CutInterval, AllowedInterval, hx]

/-- Conditioning the independent heights on a realized partition gives a product of truncated laws. -/
theorem conditional_height_rectangles {n : ℕ} (_hn : 1 ≤ n) {P : Partition n}
    (_hP : IsPartition P) (s : Equiv.Perm (Fin n)) (cut : Cut n)
    (hc : Realizes s cut P) (ε : ℝ) (_hε : 0 < ε) (law : Measure ℝ)
    (hlaw : law Set.univ = 1) (hproper : law (Set.Ici 0) = 1)
    (_hq : 0 < law (Set.Icc 0 ε)) (_hq1 : law (Set.Icc 0 ε) < 1)
    (E : Gap n → Set ℝ) (_hE : ∀ j, MeasurableSet (E j)) :
    let joint := Measure.pi (fun _ : Gap n => law)
    let fibre := {h : Gap n → ℝ | Realizes s (HeightCut ε h) P}
    joint (Set.pi Set.univ E ∩ fibre) / joint fibre =
      ∏ j : Gap n, law (E j ∩ AllowedInterval ε (cut j)) /
        law (AllowedInterval ε (cut j)) := by
  let : IsProbabilityMeasure law := ⟨hlaw⟩
  let T (j : Gap n) := CutInterval ε (cut j)
  have hf : {h : Gap n → ℝ | Realizes s (HeightCut ε h) P} = Set.pi Set.univ T := by
    ext h
    change Realizes s (HeightCut ε h) P ↔ _
    have hu : Realizes s (HeightCut ε h) P ↔ HeightCut ε h = cut :=
      ⟨fun hh => realizes_cut_unique s hh hc, fun hh => hh.symm ▸ hc⟩
    rw [hu, funext_iff]
    simp only [Set.mem_pi, Set.mem_univ, forall_const]
    apply forall_congr'
    intro j
    cases hj : cut j <;> simp [HeightCut, T, CutInterval, hj, not_lt]
  have hcongr (A : Gap n → Set ℝ) (j : Gap n) :
      law (A j ∩ T j) = law (A j ∩ AllowedInterval ε (cut j)) :=
    measure_cut_inter law hproper ε (cut j) (A j)
  have hdenom (j : Gap n) : law (T j) = law (AllowedInterval ε (cut j)) := by
    simpa only [Set.univ_inter] using hcongr (fun _ => Set.univ) j
  dsimp only
  rw [hf, ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi, ENNReal.prod_div_distrib]
  · congr 1
    · exact Finset.prod_congr rfl (fun j _ => hcongr E j)
    · exact Finset.prod_congr rfl (fun j _ => hdenom j)
  · intro i _ j _ _
    exact Or.inr (measure_ne_top law _)

end CollapsePrior
