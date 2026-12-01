module
public import ClockLikelihood.Defs
@[expose] public section
namespace ClockLikelihood

theorem age_representation (t : EdgeTree) (d : ℝ) :
    t.commonDepth d ↔ ∃ h : HeightTree, h.feasible ∧ h.age = d ∧ h.edges = t := by
  sorry

theorem same_likelihood_values (s : Shape) (m : Model) (sites : List (ℕ → Base)) :
    ageValues s m sites = clockValues s m sites := by
  ext v
  constructor
  · rintro ⟨h, hf, hs, hv⟩
    exact ⟨h.edges, ⟨h.age, (age_representation h.edges h.age).2 ⟨h, hf, rfl, rfl⟩⟩, hs, hv⟩
  · rintro ⟨t, ⟨d, hd⟩, hs, hv⟩
    obtain ⟨h, hf, _, he⟩ := (age_representation t d).1 hd
    subst t
    exact ⟨h, hf, hs, hv⟩

theorem dimension_difference (n : ℕ) (hn : 2 ≤ n) :
    (2*n-3) - (n-1) = n-2 := by
  omega

theorem globin_comparison :
    statistic (-10130.14) (-10132.47) = 4.66 := by
  norm_num [statistic]
end ClockLikelihood
