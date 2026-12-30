module

public import MDCAnomaly.Regions
public import MDCAnomaly.Main
public import MDCAnomaly.Defs

@[expose] public section
namespace MDCAnomaly

theorem profile_witness :
    closest (7/10) (99/100) (9/10) = -(gamma : ℝ) ∧
    min (adjacent (7/10) (99/100) (9/10)) (adjacent (99/100) (7/10) (9/10)) = (eta : ℝ) ∧
    gap (7/10) (99/100) (9/10) rival = -(gamma : ℝ) := by
  rw [(five_gap_values _ _ _).2.2.1]
  norm_num [closest, adjacent, remote, gamma, eta, min_def]

theorem witness_scores :
    expected (fiveParams (7/10) (99/100) (9/10)) reference reference =
      (meanCost witnessDistribution reference : ℝ) ∧
    expected (fiveParams (7/10) (99/100) (9/10)) reference rival =
      (meanCost witnessDistribution rival : ℝ) := by
  have href (w : ℕ → ℝ) :
      score w reference = w 31 + ((w 30 + ((w 6 + (0 + 0)) + (w 24 + (0 + 0)))) + 0) := rfl
  have hs : expected (fiveParams (7/10) (99/100) (9/10)) reference reference =
      (meanCost witnessDistribution reference : ℝ) := by
    rw [expected_score]
    change score (weight (7/10) (99/100) (9/10)) reference = _
    rw [href, weight31, weight6, weight24, weight30, reference_cost]
    norm_num
  refine ⟨hs, ?_⟩
  have hd := profile_witness.2.2
  unfold gap at hd
  rw [hs, reference_cost] at hd
  rw [rival_cost]
  norm_num [gamma] at hd ⊢
  linarith

theorem witness_nni_agreement :
    (nniMoves reference).map (gap (7/10) (99/100) (9/10)) =
      ((nniMoves reference).map (fun t =>
        meanCost witnessDistribution t - meanCost witnessDistribution reference)).map
        (fun v => (v : ℝ)) := by
  rw [nni_gaps, rational_nni_gaps]
  norm_num [withinCore, adjacent]

theorem global_witness :
    expected (fiveParams (7/10) (99/100) (9/10)) reference rival =
      best (weight (7/10) (99/100) (9/10)) 5 (taxa reference) := by
  obtain ⟨h1, _, h2⟩ := profile_witness
  have h : interior (7/10) (99/100) (9/10) := by norm_num [interior]
  have hg : 0 < (gamma : ℝ) := by exact_mod_cast gamma_positive
  rw [five_minimum _ _ _ h, h1, min_eq_right (by linarith)]
  unfold gap at h2
  linarith

theorem optimum_at (q : ℕ → ℝ) (s t : Tree) (ht : valid t) :
    (∀ u, valid u → taxa u = taxa t → expected q s t ≤ expected q s u) ↔
    expected q s t = best (cladeWeight q s) (taxa t).card (taxa t) := by
  simp only [expected_score]
  constructor
  · intro h
    obtain ⟨u, hu, he, hm⟩ := best_attained (cladeWeight q s) (taxa t).card
      (taxa t) (taxa_nonempty t) le_rfl
    exact le_antisymm ((h u hu he).trans_eq hm) (best_lower _ _ ht _ le_rfl)
  · intro h u hu he
    have he' := best_lower (cladeWeight q s) u hu (taxa t).card (by rw [he])
    rwa [he, ← h] at he'

end MDCAnomaly
