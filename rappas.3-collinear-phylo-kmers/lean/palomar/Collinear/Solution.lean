import Collinear.Main
import Collinear.StatisticalRisk

noncomputable section
namespace CollinearChallenge
open Collinear Collinear.JC

theorem fresh_after {k : ℕ} {a b : Anchor} (hab : follows k a b)
    {p : ℕ × ℕ} (hp : p ∈ fresh k a b) :
    a.q + k ≤ p.1 ∧ a.r + k ≤ p.2 := by
  exact Collinear.fresh_after hab hp

theorem fresh_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a b : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) (hab : follows k a b) :
    s ∪ footprint k b = s ∪ fresh k a b ∧ Disjoint s (fresh k a b) := by
  exact Collinear.fresh_union h hab

theorem chain_ordered {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : orderedSites s := by
  exact Collinear.chain_ordered h

theorem chain_score_is_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : v = ∑ p ∈ s, w p.1 p.2 := by
  exact Collinear.chain_score_is_union h

theorem chain_le_dp {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) :
    ∀ n, a.q ≤ n → v ≤ dp k w anchors n a := by
  exact Collinear.chain_le_dp h

theorem dp_attained (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (n : ℕ) (a : Anchor) (ha : a ∈ anchors) :
    ∃ s, Chain k w anchors a s (dp k w anchors n a) := by
  exact Collinear.dp_attained k w anchors n a ha

theorem optimum_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ)
    (hn : ∀ a ∈ anchors, a.q ≤ n) :
    IsGreatest {v | feasibleValue k w anchors v} (optimum k w anchors n) := by
  exact Collinear.optimum_exact k w anchors n hn

theorem certified_table_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) (hu : upperTable k w anchors d)
    (ha : attainedTable k w anchors d) :
    IsGreatest {v | feasibleValue k w anchors v} (maxList 0 (anchors.map d)) := by
  exact Collinear.certified_table_exact k w anchors d hu ha

theorem emit_pos (c a : DNA) : 0 < emit c a := by
  exact Collinear.emit_pos c a

theorem emit_sum (c : DNA) : (∑ a : DNA, emit c a) = 1 := by
  exact Collinear.emit_sum c

theorem window_in_bounds (k j : ℕ) (hj : j ≤ k) (t : Fin k) :
    j + t.val < 2 * k := by
  exact Collinear.window_in_bounds k j hj t

theorem shifted_window (k j : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k (j + 1) word =
      windowScore (centerT k) k j word := by
  exact Collinear.shifted_window k j word

theorem boundary_window (k : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k 0 word =
      windowScore (centerT k) k k word := by
  exact Collinear.boundary_window k word

theorem same_database (k : ℕ) (word : Fin k → DNA) :
    dbScore (centerS k) k word = dbScore (centerT k) k word := by
  exact Collinear.same_database k word

theorem same_database_vector (k : ℕ) :
    dbVector (centerS k) k = dbVector (centerT k) k := by
  exact Collinear.same_database_vector k

theorem full_collinear_self (center : ℕ → DNA) (n : ℕ) :
    FullCollinear center center n := by
  exact Collinear.full_collinear_self center n

theorem no_full_collinear_shift (k : ℕ) (hk : 0 < k) :
    ¬ FullCollinear (centerS k) (centerT k) (2 * k) := by
  exact Collinear.no_full_collinear_shift k hk

theorem no_database_decoder (k : ℕ) (hk : 0 < k) :
    ¬ ∃ decoder : ((Fin k → DNA) → ℝ≥0) → Prop,
      ∀ center : ℕ → DNA,
        decoder (dbVector center k) ↔ FullCollinear (centerS k) center (2 * k) := by
  exact Collinear.no_database_decoder k hk

theorem kernel_positive (a b : DNA) : 0 < kernel a b := by
  exact Collinear.JC.kernel_positive a b

theorem kernel_stochastic (a : DNA) : (∑ b : DNA, kernel a b) = 1 := by
  exact Collinear.JC.kernel_stochastic a

theorem kernel_composition (a b : DNA) :
    (∑ x : DNA, kernel a x * kernel x b) = doubleKernel a b := by
  exact Collinear.JC.kernel_composition a b

theorem reference_mass_positive (a b c : DNA) : 0 < referenceMass a b c := by
  exact Collinear.JC.reference_mass_positive a b c

theorem reference_mass_stochastic :
    (∑ a : DNA, ∑ b : DNA, ∑ c : DNA, referenceMass a b c) = 1 := by
  exact Collinear.JC.reference_mass_stochastic

theorem midpoint_marginal (a b c : DNA) :
    (∑ x : DNA, midpointMass a b c x) = referenceMass a b c := by
  exact Collinear.JC.midpoint_marginal a b c

theorem leaf_marginal (a b c : DNA) :
    (∑ x : DNA, leafMass a b c x) = referenceMass a b c := by
  exact Collinear.JC.leaf_marginal a b c

theorem joint_other_ghosts_marginal (a b c z u x : DNA) :
    (∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      (1 / 4) * kernel z u * kernel u a * kernel u x *
        doubleKernel z b * doubleKernel z c := by
  exact Collinear.JC.joint_other_ghosts_marginal a b c z u x

theorem joint_leaf_marginal (a b c x : DNA) :
    (∑ z : DNA, ∑ u : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      leafMass a b c x := by
  exact Collinear.JC.joint_leaf_marginal a b c x

theorem joint_midpoint_marginal (a b c u : DNA) :
    (∑ z : DNA, ∑ x : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) =
      midpointMass a b c u := by
  exact Collinear.JC.joint_midpoint_marginal a b c u

theorem joint_stochastic :
    (∑ a : DNA, ∑ b : DNA, ∑ c : DNA, ∑ x : DNA,
      ∑ z : DNA, ∑ u : DNA, ∑ v : DNA, ∑ y : DNA, joint a b c z u v x y) = 1 := by
  exact Collinear.JC.joint_stochastic

theorem joint_swap (a b c z u v x y : DNA) :
    joint a b c z u v x y = joint b a c z v u y x := by
  exact Collinear.JC.joint_swap a b c z u v x y

theorem reference_mass_swap (a b c : DNA) :
    referenceMass a b c = referenceMass b a c := by
  exact Collinear.JC.reference_mass_swap a b c

theorem posterior_stochastic (leaf : Bool) (a b c : DNA) :
    (∑ x : DNA, posterior leaf a b c x) = 1 := by
  exact Collinear.JC.posterior_stochastic leaf a b c

theorem posterior_background (leaf : Bool) (x : DNA) :
    posterior leaf 0 0 0 x = background leaf x := by
  exact Collinear.JC.posterior_background leaf x

theorem posterior_X (leaf : Bool) (x : DNA) :
    posterior leaf 0 1 0 x = rowX leaf x := by
  exact Collinear.JC.posterior_X leaf x

theorem posterior_Y (leaf : Bool) (x : DNA) :
    posterior leaf 1 0 0 x = rowY leaf x := by
  exact Collinear.JC.posterior_Y leaf x

theorem rows_positive (leaf : Bool) (x : DNA) :
    0 < background leaf x ∧ 0 < rowX leaf x ∧ 0 < rowY leaf x := by
  exact Collinear.JC.rows_positive leaf x

theorem rows_stochastic (leaf : Bool) :
    (∑ x : DNA, background leaf x) = 1 ∧ (∑ x : DNA, rowX leaf x) = 1 ∧
      (∑ x : DNA, rowY leaf x) = 1 := by
  exact Collinear.JC.rows_stochastic leaf

theorem window_coordinates (k b : ℕ) (r t : Fin k) :
    (r.val + t.val < k → b * k + (r.val + t.val) = b * k + r.val + t.val) ∧
    (¬ r.val + t.val < k →
      (b + 1) * k + (r.val + t.val - k) = b * k + r.val + t.val ∧
      r.val + t.val - k + 1 < k) := by
  exact Collinear.JC.window_coordinates k b r t

theorem window_column_shape (leaf branch : Bool) (k b : ℕ) (r t : Fin k) (x : DNA) :
    windowColumn leaf branch k b r.val t.val x =
      if r.val + t.val + 1 = k then markerRow leaf branch b x else background leaf x := by
  exact Collinear.JC.window_column_shape leaf branch k b r t x

theorem paired_swap_parity (m : ℕ) (b : Fin (2 * m)) :
    ((pairedSwap m b).val % 2 = 0) ↔ ¬ (b.val % 2 = 0) := by
  exact Collinear.JC.paired_swap_parity m b

theorem paired_swap_involution (m : ℕ) (b : Fin (2 * m)) :
    pairedSwap m (pairedSwap m b) = b := by
  exact Collinear.JC.paired_swap_involution m b

theorem marker_swap (leaf : Bool) (m : ℕ) (b : Fin (2 * m)) (x : DNA) :
    markerRow leaf false b.val x = markerRow leaf true (pairedSwap m b).val x := by
  exact Collinear.JC.marker_swap leaf m b x

theorem block_window_swap (leaf : Bool) (m k : ℕ) (b : Fin (2 * m))
    (r : Fin k) (word : Fin k → DNA) :
    blockWindowScore leaf false k b.val r word =
      blockWindowScore leaf true k (pairedSwap m b).val r word := by
  exact Collinear.JC.block_window_swap leaf m k b r word

theorem both_ghost_databases_equal (m k : ℕ) (word : Fin k → DNA) :
    branchDatabase false m k word = branchDatabase true m k word := by
  exact Collinear.JC.both_ghost_databases_equal m k word

theorem any_vote_aggregation_ties (m k : ℕ) (words : List (Fin k → DNA))
    (aggregate : List ℚ≥0 → ℝ) :
    aggregate (words.map (branchDatabase false m k)) =
      aggregate (words.map (branchDatabase true m k)) := by
  exact Collinear.JC.any_vote_aggregation_ties m k words aggregate

theorem bayes_le_decision {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (decision : Ω → Bool) : bayesRisk p q ≤ decisionRisk p q decision := by
  exact Collinear.JC.bayes_le_decision p q decision

theorem bayes_decision_attains {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0) :
    decisionRisk p q (bayesDecision p q) = bayesRisk p q := by
  exact Collinear.JC.bayes_decision_attains p q

theorem constant_decision_risk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (hq : (∑ x : Ω, q x) = 1) (b : Bool) :
    decisionRisk p q (fun _ => b) = 1 / 2 := by
  exact Collinear.JC.constant_decision_risk p q hp hq b

theorem independent_tie_risk {Ω : Type*} [Fintype Ω] (p q : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (hq : (∑ x : Ω, q x) = 1)
    (α : ℚ≥0) (hα : α ≤ 1) : independentTieRisk p q α = 1 / 2 := by
  exact Collinear.JC.independent_tie_risk p q hp hq α hα

theorem common_factor_risk {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (p q : Ω → ℚ≥0) (s : Λ → ℚ≥0) (hs : (∑ y : Λ, s y) = 1) :
    bayesRisk (fun z : Ω × Λ => p z.1 * s z.2)
      (fun z : Ω × Λ => q z.1 * s z.2) = bayesRisk p q := by
  exact Collinear.JC.common_factor_risk p q s hs

theorem pair_masses :
    (∑ x : MarkerPair, pairP x) = 1 ∧
    (∑ x : MarkerPair, pairQ x) = 1 ∧
    (∑ x : MarkerPair, pairEnvelope x) = 1024 / 1089 := by
  exact Collinear.JC.pair_masses

theorem pair_bayes_risk : bayesRisk pairP pairQ = 1401 / 3872 := by
  exact Collinear.JC.pair_bayes_risk

theorem pair_strict_gain : bayesRisk pairP pairQ < 1 / 2 := by
  exact Collinear.JC.pair_strict_gain

theorem repeated_masses (m : ℕ) :
    (∑ word : Fin m → MarkerPair, repeatedP m word) = 1 ∧
    (∑ word : Fin m → MarkerPair, repeatedQ m word) = 1 := by
  exact Collinear.JC.repeated_masses m

theorem background_likelihood_mass (n : ℕ) :
    (∑ word : Fin n → DNA, backgroundLikelihood n word) = 1 := by
  exact Collinear.JC.background_likelihood_mass n

theorem full_read_masses (m n : ℕ) :
    (∑ word : (Fin m → MarkerPair) × (Fin n → DNA), fullReadP m n word) = 1 ∧
    (∑ word : (Fin m → MarkerPair) × (Fin n → DNA), fullReadQ m n word) = 1 := by
  exact Collinear.JC.full_read_masses m n

theorem full_read_risk (m n : ℕ) :
    bayesRisk (fullReadP m n) (fullReadQ m n) = bayesRisk (repeatedP m) (repeatedQ m) := by
  exact Collinear.JC.full_read_risk m n

theorem repeated_one_risk : bayesRisk (repeatedP 1) (repeatedQ 1) = bayesRisk pairP pairQ := by
  exact Collinear.JC.repeated_one_risk

theorem full_read_one_pair_risk (n : ℕ) :
    bayesRisk (fullReadP 1 n) (fullReadQ 1 n) = 1401 / 3872 := by
  exact Collinear.JC.full_read_one_pair_risk n

theorem budget_certificate (a : DNA) : rowX true a * rowY true a ≤ (budget a) ^ 2 := by
  exact Collinear.JC.budget_certificate a

theorem pair_envelope_certificate (x : MarkerPair) : pairP x * pairQ x ≤ pairEnvelope x ^ 2 := by
  exact Collinear.JC.pair_envelope_certificate x

theorem repeated_envelope_certificate (m : ℕ) (word : Fin m → MarkerPair) :
    repeatedP m word * repeatedQ m word ≤ repeatedEnvelope m word ^ 2 := by
  exact Collinear.JC.repeated_envelope_certificate m word

theorem min_le_envelope (p q c : ℚ≥0) (h : p * q ≤ c ^ 2) : min p q ≤ c := by
  exact Collinear.JC.min_le_envelope p q c h

theorem repeated_envelope_mass (m : ℕ) :
    (∑ word : Fin m → MarkerPair, repeatedEnvelope m word) = (1024 / 1089 : ℚ≥0) ^ m := by
  exact Collinear.JC.repeated_envelope_mass m

theorem repeated_risk_bound (m : ℕ) :
    bayesRisk (repeatedP m) (repeatedQ m) ≤ (1024 / 1089 : ℚ≥0) ^ m / 2 := by
  exact Collinear.JC.repeated_risk_bound m

theorem full_read_risk_bound (m n : ℕ) :
    bayesRisk (fullReadP m n) (fullReadQ m n) ≤ (1024 / 1089 : ℚ≥0) ^ m / 2 := by
  exact Collinear.JC.full_read_risk_bound m n

theorem full_read_strict_gain (m n : ℕ) (hm : m ≠ 0) :
    bayesRisk (fullReadP m n) (fullReadQ m n) < 1 / 2 := by
  exact Collinear.JC.full_read_strict_gain m n hm

theorem tied_vote_risk (m n : ℕ) (b : Bool) :
    decisionRisk (fullReadP m n) (fullReadQ m n) (fun _ => b) = 1 / 2 := by
  exact Collinear.JC.tied_vote_risk m n b

end CollinearChallenge
