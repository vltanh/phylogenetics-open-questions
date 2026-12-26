import RareRoute.Main

/-! Exact Challenge interfaces, proved from the source-reviewed library.
This file has not been compiled. -/

namespace RareRouteChallenge

open RareRoute RareRoute.Graph RareRoute.MTree RareRoute.Quartet RareRoute.BitLaw
variable {k : ℕ}

/-- Theorem 1: acyclicity certificate. -/
theorem arc_rank_increases (e : Arc k) : rank e.src < rank e.dst := by
  apply RareRoute.Graph.arc_rank_increases <;> assumption

/-- Theorem 1: vertex count. -/
theorem vertex_count : Fintype.card (Vertex k) = 4*k+9 := by
  apply RareRoute.Graph.vertex_count <;> assumption

/-- Theorem 1: arc count. -/
theorem arc_count : Fintype.card (Arc k) = 5*k+9 := by
  apply RareRoute.Graph.arc_count <;> assumption

/-- Theorem 1: leaf count. -/
theorem leaf_count : Fintype.card (Leaf k) = k+4 := by
  apply RareRoute.Graph.leaf_count <;> assumption

/-- Theorem 1: level. -/
theorem cyclomatic_count :
    Fintype.card (Arc k) + 1 - Fintype.card (Vertex k) = k+1 := by
  apply RareRoute.Graph.cyclomatic_count <;> assumption

/-- Theorem 1: connected core. -/
theorem core_connected (u v : Vertex k) (hu : IsCore u) (hv : IsCore v) :
    Reach CoreAdj u v := by
  apply RareRoute.Graph.core_connected <;> assumption

/-- Theorem 1: exact bridge classification. -/
theorem bridge_iff_pendant (e : Arc k) :
    (¬Reach (DeletedAdj e) e.src e.dst) ↔ IsPendant e := by
  apply RareRoute.Graph.bridge_iff_pendant <;> assumption

/-- Equation 3: chronological realization. -/
theorem arc_clock_decreases (e : Arc k) : clockAge e.dst < clockAge e.src := by
  apply RareRoute.Graph.arc_clock_decreases <;> assumption

/-- Theorem 2: rare route. -/
theorem terminalExit_eq_zero_iff (bits : Fin (k+1) → Bool) :
    prefixExit bits k le_rfl = 0 ↔ ∀ i, bits i = true := by
  apply RareRoute.Graph.terminalExit_eq_zero_iff <;> assumption

/-- Theorem 2: actual graph contraction. -/
theorem full_contraction_is_emittedRaw (second : Bool) (bits : Fin (k+1) → Bool) :
    pruneContract second bits k le_rfl 1 =
      emittedRaw second k (prefixExit bits k le_rfl) := by
  apply RareRoute.Graph.full_contraction_is_emittedRaw <;> assumption

/-- Theorem 2: identical common metric trees. -/
theorem nonrare_literal_contractions_agree (bits : Fin (k+1) → Bool)
    (h : ¬∀ i, bits i = true) :
    contractedDisplay false bits = contractedDisplay true bits := by
  apply RareRoute.Graph.nonrare_literal_contractions_agree <;> assumption

/-- Theorem 2: distinct special trees. -/
theorem rare_literal_contractions_distinct (bits : Fin (k+1) → Bool)
    (h : ∀ i, bits i = true) :
    contractedDisplay false bits ≠ contractedDisplay true bits := by
  apply RareRoute.Graph.rare_literal_contractions_distinct <;> assumption

/-- Theorem 2: fair continuation recursion. -/
theorem sourceMass_continue (r : ℕ) (i : Fin (r+1)) :
    sourceMass (r+1) i.castSucc = sourceMass r i / 2 := by
  apply RareRoute.sourceMass_continue <;> assumption

/-- Theorem 2: fair exit recursion. -/
theorem sourceMass_exit (r : ℕ) : sourceMass (r+1) (Fin.last (r+1)) = 1/2 := by
  apply RareRoute.sourceMass_exit <;> assumption

/-- Theorem 2: normalized routing law. -/
theorem sourceMass_total (r : ℕ) : ∑ i, sourceMass r i = 1 := by
  apply RareRoute.sourceMass_total <;> assumption

/-- Theorem 3: arbitrary-channel lower bound. -/
theorem ladder_testing_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1) :
    (1-epsilon (k+1))^m/2 ≤ networkRisk k m test := by
  apply RareRoute.ladder_testing_bound <;> assumption

/-- Theorem 3: exact displayed-tree optimum. -/
theorem displayed_exact_risk (k m : ℕ) :
    networkRisk k m displayedTest = (1-epsilon (k+1))^m/2 := by
  apply RareRoute.displayed_exact_risk <;> assumption

/-- Theorem 3: necessary number of loci. -/
theorem loci_lower_bound (k m : ℕ)
    (test : (Fin m → MTree.Display) → ℝ)
    (range : ∀ d, 0 ≤ test d ∧ test d ≤ 1)
    (accuracy : networkRisk k m test ≤ 1/4) :
    (2:ℝ)^k ≤ m := by
  apply RareRoute.loci_lower_bound <;> assumption

/-- Section 5: literal rare-A quartet distances. -/
theorem fourSums_rareA (k : ℕ) :
    fourSums (emittedRaw false k 0) = (k+10,k+8,k+10) := by
  apply RareRoute.MTree.fourSums_rareA <;> assumption

/-- Section 5: literal rare-B quartet distances. -/
theorem fourSums_rareB (k : ℕ) :
    fourSums (emittedRaw true k 0) = (k+10,k+10,k+8) := by
  apply RareRoute.MTree.fourSums_rareB <;> assumption

/-- Section 5: literal C quartet distances. -/
theorem fourSums_C (second : Bool) (k : ℕ) :
    fourSums (emittedRaw second k 1) = (k+7,k+11,k+11) := by
  apply RareRoute.MTree.fourSums_C <;> assumption

/-- Section 5: literal side-exit quartet distances. -/
theorem fourSums_side (second : Bool) (k source : ℕ)
    (hs : 2 ≤ source) (hupper : source ≤ k+1) :
    fourSums (emittedRaw second k source) = (k+9,k+11,k+11) := by
  apply RareRoute.MTree.fourSums_side <;> assumption

/-- Theorem 4: standard MSC kernel on actual metric trees. -/
theorem metricCF_route (second : Bool) (k : ℕ) (source : Fin (k+2)) (j : Fin 3) :
    metricCF (MTree.emittedRaw second k source.val) j = routeCF second k source j := by
  apply RareRoute.Quartet.metricCF_route <;> assumption

/-- Theorem 4: left quartet law. -/
theorem routed_left (k : ℕ) : routedCF false k = p (epsilon (k+1)) := by
  apply RareRoute.Quartet.routed_left <;> assumption

/-- Theorem 4: right quartet law. -/
theorem routed_right (k : ℕ) : routedCF true k = q (epsilon (k+1)) := by
  apply RareRoute.Quartet.routed_right <;> assumption

/-- Theorem 5: affinity separation. -/
theorem rho_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) :
    1-e^2/2 ≤ rho e ∧ rho e ≤ 1-e^2/6 := by
  apply RareRoute.Quartet.rho_bounds <;> assumption

/-- Theorem 5: product testing bounds. -/
theorem sample_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (rho e^m)^2/4 ≤ sampleRisk e m ∧ sampleRisk e m ≤ rho e^m/2 := by
  apply RareRoute.Quartet.sample_bounds <;> assumption

/-- Theorem 5: explicit finite-sample bounds. -/
theorem sample_bounds_explicit {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (1-(m:ℝ)*e^2)/4 ≤ sampleRisk e m ∧
      sampleRisk e m ≤ (1-e^2/6)^m/2 := by
  apply RareRoute.Quartet.sample_bounds_explicit <;> assumption

/-- Theorem 5: quadratic necessary number of loci. -/
theorem quartet_loci_lower (k m : ℕ)
    (accuracy : sampleRisk (epsilon (k+1)) m ≤ 1/8) :
    (2:ℝ)^(2*k+1) ≤ m := by
  apply RareRoute.Quartet.quartet_loci_lower <;> assumption

/-- Theorem 5: sufficient number of loci. -/
theorem sufficient_loci {e δ : ℝ} (he : 0 < e) (heh : e ≤ 1/2)
    (hd : 0 < δ) (m : ℕ)
    (hm : Real.log (1/(2*δ))/(e^2/6) ≤ m) : sampleRisk e m ≤ δ := by
  apply RareRoute.Quartet.sufficient_loci <;> assumption

/-- Theorem 2: uniform literal switch expectation. -/
theorem literal_exit_expectation (k : ℕ) (f : ℕ → ℝ) :
    bitAverage (k+1) (fun bits => f (prefixExit bits k le_rfl)) =
      ∑ i : Fin (k+2), sourceMass (k+1) i * f i.val := by
  apply RareRoute.BitLaw.literal_exit_expectation <;> assumption

/-- Theorem 2: exact literal switch law. -/
theorem uniform_bit_pushforward (k : ℕ) (i : Fin (k+2)) :
    (∑ bits : Fin (k+1) → Bool,
      if prefixExit bits k le_rfl = i.val then (1:ℝ) else 0) / (2:ℝ)^(k+1) =
        sourceMass (k+1) i := by
  apply RareRoute.BitLaw.uniform_bit_pushforward <;> assumption

/-- Section 5: direct graph-to-four-point bridge. -/
theorem fourSums_literal {k : ℕ} (second : Bool) (bits : Fin (k+1) → Bool) :
    fourSums (Graph.pruneContract second bits k le_rfl 1) =
      if Graph.prefixExit bits k le_rfl = 0 then
        if second then (k+10,k+10,k+8) else (k+10,k+8,k+10)
      else if Graph.prefixExit bits k le_rfl = 1 then
        (k+7,k+11,k+11)
      else (k+9,k+11,k+11) := by
  apply RareRoute.MTree.fourSums_literal <;> assumption

/-- Theorem 4: left coordinates at least 1/8. -/
theorem p_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ p e i := by
  apply RareRoute.Quartet.p_coordinate_lower <;> assumption

/-- Theorem 4: right coordinates at least 1/8. -/
theorem q_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ q e i := by
  apply RareRoute.Quartet.q_coordinate_lower <;> assumption

/-- Theorem 4: the specified laws differ. -/
theorem laws_distinct {e : ℝ} (he : 0 < e) : p e ≠ q e := by
  apply RareRoute.Quartet.laws_distinct <;> assumption

/-- Theorem 5: explicit logarithmic sufficient locus count. -/
theorem ladder_sufficient_loci {δ : ℝ} (hd : 0 < δ) (k m : ℕ)
    (hm : 6*(4:ℝ)^(k+1)*Real.log (1/(2*δ)) ≤ m) :
    sampleRisk (epsilon (k+1)) m ≤ δ := by
  apply RareRoute.Quartet.ladder_sufficient_loci <;> assumption

end RareRouteChallenge
