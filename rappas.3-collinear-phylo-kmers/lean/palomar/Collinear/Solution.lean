import Collinear.Main
import Collinear.DatabaseRisk

noncomputable section
namespace CollinearChallenge
open Collinear Collinear.JC
local attribute [instance] Classical.propDecidable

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

theorem iid_total {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (N : ℕ) :
    (∑ sample : Fin N → Ω, iid p N sample) = (∑ x : Ω, p x)^N := by
  exact Collinear.JC.iid_total p N

theorem event_complement {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) :
    eventMass p E + eventMass p (fun x => ¬ E x) = ∑ x : Ω, p x := by
  exact Collinear.JC.event_complement p E

theorem event_mono {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E F : Ω → Prop)
    (h : ∀ x, E x → F x) : eventMass p E ≤ eventMass p F := by
  exact Collinear.JC.event_mono p E F h

theorem event_union_bound {Ω T : Type*} [Fintype Ω] [Fintype T]
    (p : Ω → ℚ≥0) (E : T → Ω → Prop) :
    eventMass p (fun x => ∃ t, E t x) ≤ ∑ t : T, eventMass p (E t) := by
  exact Collinear.JC.event_union_bound p E

theorem iid_restrict {Ω : Type*} (p : Ω → ℚ≥0) (E : Ω → Prop)
    (N : ℕ) (sample : Fin N → Ω) :
    iid (fun x => if E x then p x else 0) N sample =
      if ∀ i, E (sample i) then iid p N sample else 0 := by
  exact Collinear.JC.iid_restrict p E N sample

theorem iid_event_all {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) (N : ℕ) :
    eventMass (iid p N) (fun sample => ∀ i, E (sample i)) = (eventMass p E)^N := by
  exact Collinear.JC.iid_event_all p E N

theorem iid_misses {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℚ≥0)
    (hp : (∑ x : Ω, p x) = 1) (t : Ω) (N : ℕ) :
    eventMass (iid p N) (fun sample => ∀ i, sample i ≠ t) = (1-p t)^N := by
  exact Collinear.JC.iid_misses p hp t N

theorem coupon_failure {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Ω]
    (p : Ω → ℚ≥0) (hp : (∑ x : Ω, p x) = 1)
    (target : T → Ω) (a : ℚ≥0) (ha : ∀ w, p (target w) = a) (N : ℕ) :
    eventMass (iid p N) (fun sample => ¬ covered target sample) ≤
      Fintype.card T * (1-a)^N := by
  exact Collinear.JC.coupon_failure p hp target a ha N

theorem ref_prob_total : (∑ c : RefColumn, refProb c) = 1 := by
  exact Collinear.JC.ref_prob_total

theorem ref_prob_unanimous (a : DNA) : refProb (unanimous a) = 53/2048 := by
  exact Collinear.JC.ref_prob_unanimous a

theorem posterior_cap (leaf : Bool) (a b c x : DNA) : posterior leaf a b c x ≤ 85/106 := by
  exact Collinear.JC.posterior_cap leaf a b c x

theorem posterior_unanimous (a : DNA) : posterior false a a a a = 85/106 := by
  exact Collinear.JC.posterior_unanimous a

theorem col_posterior_total (leaf branch : Bool) (c : RefColumn) :
    (∑ a : DNA, colPosterior leaf branch c a) = 1 := by
  exact Collinear.JC.col_posterior_total leaf branch c

theorem flat_column_at (k N : ℕ) (hk : 0 < k) (A : Fin N → Fin k → RefColumn)
    (b : Fin N) (t : Fin k) : flatColumn k N A (b.val*k+t.val) = A b t := by
  exact Collinear.JC.flat_column_at k N hk A b t

theorem full_database_cap (branch : Bool) (n k : ℕ) (A : ℕ → RefColumn) (w : Fin k → DNA) :
    fullDatabase branch n k A w ≤ (85/106 : ℚ≥0)^k := by
  exact Collinear.JC.full_database_cap branch n k A w

theorem covered_saturates (k N : ℕ) (hk : 0 < k) (A : Fin N → Fin k → RefColumn)
    (hA : covered (unanimousBlock k) A) : saturated k N A := by
  exact Collinear.JC.covered_saturates k N hk A hA

theorem unanimous_block_mass (k : ℕ) (w : Fin k → DNA) :
    iid refProb k (unanimousBlock k w) = (53/2048 : ℚ≥0)^k := by
  exact Collinear.JC.unanimous_block_mass k w

theorem reference_sample_total (k N : ℕ) :
    (∑ A : Fin N → Fin k → RefColumn, iid (iid refProb k) N A) = 1 := by
  exact Collinear.JC.reference_sample_total k N

theorem uncovered_probability (k N : ℕ) :
    eventMass (iid (iid refProb k) N) (fun A => ¬ covered (unanimousBlock k) A) ≤
      failureBound k N := by
  exact Collinear.JC.uncovered_probability k N

theorem saturation_probability (k N : ℕ) (hk : 0 < k) :
    eventMass (iid (iid refProb k) N) (fun A => ¬ saturated k N A) ≤ failureBound k N := by
  exact Collinear.JC.saturation_probability k N hk

theorem conditional_read_total (branch : Bool) (k N : ℕ)
    (A : Fin N → Fin k → RefColumn) :
    (∑ q : Fin N → Fin k → DNA, conditionalRead branch k N A q) = 1 := by
  exact Collinear.JC.conditional_read_total branch k N A

theorem joint_reference_marginal (branch : Bool) (k N : ℕ)
    (A : Fin N → Fin k → RefColumn) :
    (∑ q : Fin N → Fin k → DNA, jointRead branch k N (A,q)) =
      iid (iid refProb k) N A := by
  exact Collinear.JC.joint_reference_marginal branch k N A

theorem joint_read_total (branch : Bool) (k N : ℕ) :
    (∑ z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA), jointRead branch k N z) = 1 := by
  exact Collinear.JC.joint_read_total branch k N

theorem decision_event_lower {A Q : Type*} [Fintype A] [Fintype Q]
    (p q : A × Q → ℚ≥0) (r : A → ℚ≥0) (E : A → Prop)
    (decision : A × Q → Bool) (tie : A → Bool)
    (hp : ∀ a, (∑ x : Q, p (a,x)) = r a)
    (hq : ∀ a, (∑ x : Q, q (a,x)) = r a)
    (hd : ∀ a, E a → ∀ x, decision (a,x) = tie a) :
    eventMass r E / 2 ≤ decisionRisk p q decision := by
  exact Collinear.JC.decision_event_lower p q r E decision tie hp hq hd

theorem tied_saturation_risk (k N : ℕ) (hk : 0 < k)
    (decision : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA) → Bool)
    (tie : (Fin N → Fin k → RefColumn) → Bool)
    (hd : ∀ A, saturated k N A → ∀ q, decision (A,q) = tie A) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N) decision + failureBound k N := by
  exact Collinear.JC.tied_saturation_risk k N hk decision tie hd

theorem joint_read_product (branch : Bool) (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) :
    jointRead branch k N z =
      ∏ b : Fin N, ∏ t : Fin k, refProb (z.1 b t) * colPosterior true branch (z.1 b t) (z.2 b t) := by
  exact Collinear.JC.joint_read_product branch k N z

theorem site_envelope_certificate (c : RefColumn) (a : DNA) :
    siteP c a * siteQ c a ≤ siteEnvelope c a ^ 2 := by
  exact Collinear.JC.site_envelope_certificate c a

theorem site_envelope_total : (∑ c : RefColumn, ∑ a : DNA, siteEnvelope c a) = 1023/1024 := by
  exact Collinear.JC.site_envelope_total

theorem product_envelope {I : Type*} [Fintype I] (p q c : I → ℚ≥0)
    (h : ∀ i, p i * q i ≤ c i ^ 2) :
    (∏ i : I, p i) * (∏ i : I, q i) ≤ (∏ i : I, c i)^2 := by
  exact Collinear.JC.product_envelope p q c h

theorem sample_envelope_certificate (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) :
    jointRead false k N z * jointRead true k N z ≤ sampleEnvelope k N z ^ 2 := by
  exact Collinear.JC.sample_envelope_certificate k N z

theorem sample_envelope_total (k N : ℕ) :
    (∑ z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA), sampleEnvelope k N z) =
      (1023/1024 : ℚ≥0)^(k*N) := by
  exact Collinear.JC.sample_envelope_total k N

theorem unconditional_bayes_bound (k N : ℕ) :
    bayesRisk (jointRead false k N) (jointRead true k N) ≤ (1023/1024 : ℚ≥0)^(k*N)/2 := by
  exact Collinear.JC.unconditional_bayes_bound k N

theorem column_swap_identities (c : RefColumn) :
    swapColumn (swapColumn c) = c ∧ refProb (swapColumn c) = refProb c ∧
    ∀ leaf branch a, colPosterior leaf branch (swapColumn c) a =
      colPosterior leaf (!branch) c a := by
  exact Collinear.JC.column_swap_identities c

theorem alignment_swap_identities (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    swapAlignment k N (swapAlignment k N A) = A ∧
    iid (iid refProb k) N (swapAlignment k N A) = iid (iid refProb k) N A := by
  exact Collinear.JC.alignment_swap_identities k N A

theorem flat_column_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn) (j : ℕ) :
    flatColumn k N (swapAlignment k N A) j = swapColumn (flatColumn k N A j) := by
  exact Collinear.JC.flat_column_swap k N A j

theorem database_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (branch : Bool) (w : Fin k → DNA) :
    databaseView k N (swapAlignment k N A) branch w = databaseView k N A (!branch) w := by
  exact Collinear.JC.database_swap k N A branch w

theorem saturation_swap (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    saturated k N (swapAlignment k N A) ↔ saturated k N A := by
  exact Collinear.JC.saturation_swap k N A

theorem joint_read_swap (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) (branch : Bool) :
    jointRead branch k N (swapObservation k N z) = jointRead (!branch) k N z := by
  exact Collinear.JC.joint_read_swap k N z branch

theorem invariant_event_risk {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω)
    (p q : Ω → ℚ≥0) (E : Ω → Prop) (decision : Ω → Bool)
    (hp : ∀ x, p (e x) = q x) (hq : ∀ x, q (e x) = p x)
    (hE : ∀ x, E (e x) ↔ E x)
    (hd : ∀ x, E x → decision (e x) = decision x) :
    eventMass p E / 2 ≤ decisionRisk p q decision := by
  exact Collinear.JC.invariant_event_risk e p q E decision hp hq hE hd

theorem swap_invariant_saturation_risk (k N : ℕ) (hk : 0 < k)
    (decision : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA) → Bool)
    (hd : ∀ z, saturated k N z.1 → decision (swapObservation k N z) = decision z) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N) decision + failureBound k N := by
  exact Collinear.JC.swap_invariant_saturation_risk k N hk decision hd

theorem database_query_risk (k N : ℕ) (hk : 0 < k)
    (rule : (Bool → (Fin k → DNA) → ℚ≥0) → (Fin N → Fin k → DNA) → Bool) :
    1 ≤ 2 * decisionRisk (jointRead false k N) (jointRead true k N)
      (databaseQueryDecision k N rule) + failureBound k N := by
  exact Collinear.JC.database_query_risk k N hk rule

end CollinearChallenge
