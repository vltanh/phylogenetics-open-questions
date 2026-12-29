module
public import ClockLikelihood.Defs
@[expose] public section
namespace ClockLikelihood

private theorem edges_have_common_depth (h : HeightTree) (hf : h.feasible) :
    h.edges.commonDepth h.age := by
  induction h with
  | tip i => simp [HeightTree.edges, HeightTree.age, EdgeTree.commonDepth]
  | fork time l r ihL ihR =>
    obtain ⟨hl, hr, hL, hR⟩ := hf
    simp only [HeightTree.edges, HeightTree.age, EdgeTree.commonDepth]
    refine ⟨sub_nonneg.mpr hl, sub_nonneg.mpr hr, ?_, ?_⟩
    · simpa only [sub_sub_cancel, HeightTree.age] using ihL hL
    · simpa only [sub_sub_cancel, HeightTree.age] using ihR hR

theorem age_representation (t : EdgeTree) (d : ℝ) :
    t.commonDepth d ↔ ∃ h : HeightTree, h.feasible ∧ h.age = d ∧ h.edges = t := by
  constructor
  · intro hd
    induction t generalizing d with
    | tip i =>
      have hzero : d = 0 := hd
      subst d
      exact ⟨.tip i, trivial, rfl, rfl⟩
    | fork a b left right ihL ihR =>
      obtain ⟨ha, hb, hL, hR⟩ := hd
      obtain ⟨l, hl, hlAge, hlEdges⟩ := ihL (d-a) hL
      obtain ⟨r, hr, hrAge, hrEdges⟩ := ihR (d-b) hR
      refine ⟨.fork d l r, ⟨by rw [hlAge]; linarith, by rw [hrAge]; linarith, hl, hr⟩,
        rfl, ?_⟩
      simp [HeightTree.edges, hlAge, hrAge, hlEdges, hrEdges]
  · rintro ⟨h, hf, rfl, rfl⟩
    exact edges_have_common_depth h hf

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
