module

public import VoteWeights.Main

@[expose] public noncomputable section

namespace VoteWeightsChallenge

open VoteWeights Finset Filter
open scoped BigOperators Classical Topology

theorem unweighted_two_voters (v : Fin 2 → Vote) (constrained : Bool) :
    majority constrained v ↔ ∃ i, v i = Vote.yes := by
  exact VoteWeights.unweighted_two_voters v constrained

theorem posterior_edge_odds {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (_p : π ∈ Set.Ioo 0 1) (covers : ∀ i, q i ∈ Set.Ioo 0 1)
    (_accuracy : ∀ i, r i ∈ Set.Ioo 0 1) :
    voteOdds π q r v = (π / (1 - π)) * (∏ i : Fin k, accuracyOdds (r i) (v i)) := by
  exact VoteWeights.posterior_edge_odds π q r v _p covers _accuracy

theorem agreement_factorization {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (i j : Fin k) (distinct : i ≠ j) :
    pairMoment π q r i j = (q i * (2 * r i - 1)) * (q j * (2 * r j - 1)) := by
  exact VoteWeights.agreement_factorization π q r i j distinct

theorem cross_mask_count {m r : ℕ} (fragment : Fin m → Option (Fin r)) :
    crossPotential fragment = m ^ 2 -
      (Finset.univ.filter fun i => (fragment i).isSome = true).card ^ 2 := by
  exact VoteWeights.cross_mask_count fragment

theorem vote_mean {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (i : Fin k) :
    (∑ v : Fin k → Vote, (π * voteMass q r true v +
       (1 - π) * voteMass q r false v) * voteValue (v i)) =
      (2 * π - 1) * (q i * (2 * r i - 1)) := by
  exact VoteWeights.vote_mean π q r i

theorem pair_recovery (bias ui uj mi mj cij : ℝ)
    (hi : 0 < ui) (hj : uj ≠ 0) (unequal : bias ≠ 0)
    (ei : mi = bias * ui) (ej : mj = bias * uj) (eij : cij = ui * uj) :
    Real.sqrt (cij * mi / mj) = ui ∧ mi / ui = bias ∧ cij / ui = uj := by
  exact VoteWeights.pair_recovery bias ui uj mi mj cij hi hj unequal ei ej eij

theorem balanced_pair_law (q r s : Fin 2 → ℝ)
    (h : (2*r 0-1)*(2*r 1-1) = (2*s 0-1)*(2*s 1-1)) (v : Fin 2 → Vote) :
    (voteMass q r true v + voteMass q r false v) / 2 =
      (voteMass q s true v + voteMass q s false v) / 2 := by
  exact VoteWeights.balanced_pair_law q r s h v

theorem unbalanced_recovery {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (i j : Fin k) (distinct : i ≠ j)
    (oriented : 0 < q i * (2 * r i - 1)) (informative : q j * (2 * r j - 1) ≠ 0)
    (bias : 2 * π - 1 ≠ 0) :
    let m := fun a => ∑ v : Fin k → Vote,
      (π * voteMass q r true v + (1 - π) * voteMass q r false v) * voteValue (v a)
    let w := Real.sqrt (pairMoment π q r i j * m i / m j)
    w = q i * (2 * r i - 1) ∧ m i / w = 2 * π - 1 ∧
      pairMoment π q r i j / w = q j * (2 * r j - 1) := by
  exact VoteWeights.unbalanced_recovery π q r i j distinct oriented informative bias

theorem weightedCVC_majority (x : Trial) :
    weightedCVC ![1,1,1] x = true ↔ majority true (trialVotes x) := by
  exact VoteWeights.weightedCVC_majority x

theorem weightedCVC_first (x : Trial) : weightedCVC ![3,1,1] x = x.2.1 := by
  exact VoteWeights.weightedCVC_first x

theorem weightedCVC_second (x : Trial) : weightedCVC ![1,3,1] x = x.2.2.1 := by
  exact VoteWeights.weightedCVC_second x

theorem trialMass_nonneg (x : Trial) : 0 ≤ trialMass x := by
  exact VoteWeights.trialMass_nonneg x

theorem score_bound (x : Trial) : |score x| ≤ 1 := by
  exact VoteWeights.score_bound x

theorem trialMass_sum : ∑ x, trialMass x = 1 := by
  exact VoteWeights.trialMass_sum

theorem goodVote_mass : (∑ x, if goodVote x then trialMass x else 0) = 9/10 := by
  exact VoteWeights.goodVote_mass

theorem majorityVote_mass : (∑ x, if majorityVote x then trialMass x else 0) = 771/1000 := by
  exact VoteWeights.majorityVote_mass

theorem goodVote_score : (∑ x, if goodVote x then trialMass x * score x else 0) = 9/250 := by
  exact VoteWeights.goodVote_score

theorem score_mean : (∑ x, trialMass x * score x) = 3/100 := by
  exact VoteWeights.score_mean

theorem voteMass_sum {k : ℕ} (q r : Fin k → ℝ) (y : Bool) :
    ∑ v, voteMass q r y v = 1 := by
  exact VoteWeights.voteMass_sum q r y

theorem voteMass_nonneg {k : ℕ} (q r : Fin k → ℝ) (y : Bool) (v : Fin k → Vote)
    (covers : ∀ i, q i ∈ Set.Icc 0 1)
    (accuracy : ∀ i, 0 < q i → r i ∈ Set.Icc 0 1) :
    0 ≤ voteMass q r y v := by
  exact VoteWeights.voteMass_nonneg q r y v covers accuracy

theorem vote_abs_mean {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (i : Fin k) :
    (∑ v : Fin k → Vote, (π * voteMass q r true v +
      (1 - π) * voteMass q r false v) * |voteValue (v i)|) = q i := by
  exact VoteWeights.vote_abs_mean π q r i

theorem posterior_edge_odds_supported {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (prior : π ∈ Set.Ioo 0 1) (covers : ∀ i, q i ∈ Set.Icc 0 1)
    (accuracy : ∀ i, 0 < q i → r i ∈ Set.Ioo 0 1)
    (possible : 0 < π * voteMass q r true v + (1 - π) * voteMass q r false v) :
    0 < π * voteMass q r true v ∧ 0 < (1 - π) * voteMass q r false v ∧
      voteOdds π q r v = (π / (1 - π)) * ∏ i : Fin k, accuracyOdds (r i) (v i) := by
  exact VoteWeights.posterior_edge_odds_supported π q r v prior covers accuracy possible

theorem posterior_logistic {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (prior : π ∈ Set.Ioo 0 1) (covers : ∀ i, q i ∈ Set.Icc 0 1)
    (accuracy : ∀ i, 0 < q i → r i ∈ Set.Ioo 0 1)
    (possible : 0 < π * voteMass q r true v + (1 - π) * voteMass q r false v) :
    let A := π * voteMass q r true v
    let B := (1 - π) * voteMass q r false v
    let score := Real.log (π / (1 - π)) +
      ∑ i ∈ univ.filter (fun i => v i ≠ Vote.abstain),
        voteValue (v i) * Real.log (r i / (1 - r i))
    A / (A + B) ∈ Set.Ioo 0 1 ∧ A / (A + B) = 1 / (1 + Real.exp (-score)) := by
  exact VoteWeights.posterior_logistic π q r v prior covers accuracy possible

theorem posterior_optimal {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (possible : 0 < π * voteMass q r true v + (1 - π) * voteMass q r false v)
    (x : ℝ) (decision : Bool) :
    let A := π * voteMass q r true v
    let B := (1 - π) * voteMass q r false v
    let w := A / (A + B)
    let loss := fun t : ℝ => A * (1 - t)^2 + B * t^2
    loss w ≤ loss x ∧ (loss w = loss x ↔ x = w) ∧
      (if 1/2 ≤ w then B else A) ≤ (if decision then B else A) := by
  exact VoteWeights.posterior_optimal π q r v possible x decision

theorem all_abstain_excluded {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) :
    let v : Fin k → Vote := fun _ => Vote.abstain
    let A := π * voteMass q r true v
    let B := (1 - π) * voteMass q r false v
    eligibleVotes v = 0 ∧ (∀ constrained, ¬ majority constrained v) ∧
      (if 0 < eligibleVotes v then A / (A + B) else 0) = 0 ∧
      (0 < A + B → A / (A + B) = π) := by
  exact VoteWeights.all_abstain_excluded π q r

theorem oriented_anchor_recovery {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (i j h : Fin k)
    (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h)
    (oriented : 0 < q i * (2 * r i - 1))
    (informativeJ : q j * (2 * r j - 1) ≠ 0)
    (informativeH : q h * (2 * r h - 1) ≠ 0) :
    let mass := fun v : Fin k → Vote => π * voteMass q r true v + (1 - π) * voteMass q r false v
    let mean := ∑ v, mass v * voteValue (v i)
    let coverage := fun a => ∑ v, mass v * |voteValue (v a)|
    let w := Real.sqrt (pairMoment π q r i j * pairMoment π q r i h / pairMoment π q r j h)
    let strength := fun a => if a = i then w else pairMoment π q r i a / w
    w = q i * (2 * r i - 1) ∧ (1 + mean / w) / 2 = π ∧
      ∀ a, coverage a = q a ∧ strength a = q a * (2 * r a - 1) ∧
        (0 < q a → (1 + strength a / coverage a) / 2 = r a) := by
  exact VoteWeights.oriented_anchor_recovery π q r i j h hij hih hjh oriented informativeJ informativeH

theorem unbalanced_calibration {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (i j : Fin k) (distinct : i ≠ j)
    (oriented : 0 < q i * (2 * r i - 1)) (informative : q j * (2 * r j - 1) ≠ 0)
    (bias : 2 * π - 1 ≠ 0) :
    let mass := fun v : Fin k → Vote => π * voteMass q r true v + (1 - π) * voteMass q r false v
    let mean := fun a => ∑ v, mass v * voteValue (v a)
    let coverage := fun a => ∑ v, mass v * |voteValue (v a)|
    let w := Real.sqrt (pairMoment π q r i j * mean i / mean j)
    let strength := fun a => if a = i then w else pairMoment π q r i a / w
    w = q i * (2 * r i - 1) ∧ (1 + mean i / w) / 2 = π ∧
      ∀ a, coverage a = q a ∧ strength a = q a * (2 * r a - 1) ∧
        (0 < q a → (1 + strength a / coverage a) / 2 = r a) := by
  exact VoteWeights.unbalanced_calibration π q r i j distinct oriented informative bias

theorem balanced_pair_example :
    let q : Fin 2 → ℝ := fun _ => 1
    let r : Fin 2 → ℝ := ![9/10, 3/5]
    let s : Fin 2 → ℝ := ![7/10, 7/10]
    let v := ![Vote.yes, Vote.no]
    (∀ z : Fin 2 → Vote,
      (voteMass q r true z + voteMass q r false z) / 2 =
      (voteMass q s true z + voteMass q s false z) / 2) ∧
    voteOdds (1/2) q r v = 6 ∧ voteOdds (1/2) q s v = 1 := by
  exact VoteWeights.balanced_pair_example

theorem vote_fraction_example :
    let q : Fin 2 → ℝ := fun _ => 1
    let r : Fin 2 → ℝ := ![9/10, 3/5]
    let v := ![Vote.yes, Vote.no]
    let w := ![Vote.no, Vote.yes]
    yesVotes v = 1 ∧ yesVotes w = 1 ∧ eligibleVotes v = 2 ∧ eligibleVotes w = 2 ∧
      voteOdds (1/2) q r v = 6 ∧ voteOdds (1/2) q r w = 1/6 := by
  exact VoteWeights.vote_fraction_example

theorem chain_partition_iff {N : ℕ} (d : ℕ) (b c : Fin N → Bool) :
    (chainGraph d b).Reachable = (chainGraph d c).Reachable ↔ b = c := by
  exact VoteWeights.chain_partition_iff d b c

theorem chain_singleton_iff {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote)
    (x : ChainVertex N d) : singletonClass (chainVoter d v) x ↔ chainDetached d v x := by
  exact VoteWeights.chain_singleton_iff d hd v x

theorem chain_vote_bridge {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote) (i : Fin N) :
    chainVote d v (bridgeStart d i) (bridgeEnd d i) = v i := by
  exact VoteWeights.chain_vote_bridge d hd v i

theorem chain_vote_internal {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote)
    (x y : ChainVertex N d) (h : x.1 = y.1) : chainVote d v x y ≠ .no := by
  exact VoteWeights.chain_vote_internal d hd v x y h

theorem chain_vote_full_internal {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (v : Fin N → Vote)
    (full : ∀ i, v i ≠ .abstain) (x y : ChainVertex N d) (h : x.1 = y.1) :
    chainVote d v x y = .yes := by
  exact VoteWeights.chain_vote_full_internal d hd v full x y h

theorem chain_weighted_graph {N k : ℕ} (d : ℕ) (hd : 2 ≤ d)
    (w : Fin k → ℕ) (v : Fin k → Fin N → Vote)
    (full : ∃ j, 0 < w j ∧ ∀ i, v j i ≠ .abstain) :
    weightedGraph (chainGraph d (fun _ : Fin N => true)) w (fun j => chainVoter d (v j)) =
      chainGraph d (fun i => weightedSupport w (fun j => v j i)) := by
  exact VoteWeights.chain_weighted_graph d hd w v full

theorem chain_voted_graph {N : ℕ} (d : ℕ) (hd : 2 ≤ d) (w : Fin 3 → ℕ)
    (hw : 0 < w 0) (f : Fin N → Trial) :
    weightedGraph (chainGraph d (fun _ : Fin N => true)) w
      (fun j => chainVoter d (fun i => trialVotes (f i) j)) =
      chainGraph d (fun i => weightedCVC w (f i)) := by
  exact VoteWeights.chain_voted_graph d hd w hw f

theorem bin_log_limit (n : ℕ → ℕ) (p t : ℕ → ℝ) (x c : ℝ) (hc : 0 < c)
    (pp : ∀ᶠ m in atTop, p m ∈ Set.Icc (0 : ℝ) 1)
    (hp : Tendsto p atTop (𝓝 0))
    (mean : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) * p m - x * Real.log (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => binTail (n m) (p m) (t m)) atTop
      (𝓝 (if x < c then 1 else if x = c then 1 / 2 else 0)) := by
  exact VoteWeights.bin_log_limit n p t x c hc pp hp mean thresh

theorem wcc_exists {X : Type*} [DecidableEq X] (G : Finset (X × X)) (k : ℕ → ℝ)
    (S : Finset X) : ∃ P, WCC G k S P := by
  exact VoteWeights.wcc_exists G k S

theorem wcc_unique_of_cuts {m : ℕ} {G : Finset (Link m)} {k : ℕ → ℝ} (hm : 0 < m)
    (cross : (cutWeight G univ (block m 0) : ℝ) ≤ k (2*m))
    (inner : ∀ (i : Fin 2) (A : Finset (Vert m)), A.Nonempty → A ⊆ block m i →
      A.card ≤ m / 2 → max (k (2*m)) (k m) < (cutWeight G (block m i) A : ℝ))
    {P : Finset (Finset (Vert m))} (h : WCC G k univ P) :
    P = univ.image (block m) := by
  exact VoteWeights.wcc_unique_of_cuts hm cross inner h

theorem degree_order (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : c < a * d) :
    Asymptotics.IsTheta atTop
      (fun m : ℕ => binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      (fun m : ℕ => (m : ℝ) ^ (-degreeRate c (a*d)) / √(Real.log (m : ℝ))) := by
  exact VoteWeights.degree_order n t a d c ha hd hc size thresh regime

theorem degree_upper (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c critical : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hcrit : c < critical)
    (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : critical ≤ a * d) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      atTop (nhds 0) := by
  exact VoteWeights.degree_upper n t a d c critical ha hd hc hcrit rate size thresh regime

theorem degree_lower (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c critical : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hcrit : c < critical)
    (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : a * d < critical) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      atTop atTop := by
  exact VoteWeights.degree_lower n t a d c critical ha hd hc hcrit rate size thresh regime

theorem degree_critical (c : ℝ) (hc : 0 < c) :
    ∃ x : ℝ, c < x ∧ degreeRate c x = 1 ∧ 1 + c < x ∧
      ∀ y : ℝ, c < y → degreeRate c y = 1 → y = x := by
  exact VoteWeights.degree_critical c hc

theorem total_mass (N : ℕ) : trialProb N (fun _ => True) = 1 := by
  exact VoteWeights.total_mass N

theorem tilted_recovery (N d : ℕ) :
    (9/10 : ℝ)^N - (√((9/10)^2 - (9/250)^2))^N ≤
      trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  exact VoteWeights.tilted_recovery N d

theorem bridge_marginal {N : ℕ} (i : Fin N) (v : Trial → Bool) :
    trialProb N (fun f => v (f i) = true) = ∑ x, if v x then trialMass x else 0 := by
  exact VoteWeights.bridge_marginal i v

theorem majority_accuracy {N : ℕ} (i : Fin N) :
    trialProb N (fun f => weightedCVC ![1,1,1] (f i) = (f i).1) = 771/1000 := by
  exact VoteWeights.majority_accuracy i

theorem weighted_accuracy {N : ℕ} (i : Fin N) :
    |trialProb N (fun f => weightedCVC (chooseWeights f) (f i) = (f i).1) - 9/10| ≤
      (√(1 - (3/100)^2))^N := by
  exact VoteWeights.weighted_accuracy i

theorem recovery_upper (N d : ℕ) :
    trialProb N (fun f => samePartition d (chooseWeights f) f) ≤
      (9/10 : ℝ)^N + (3/5 : ℝ)^N := by
  exact VoteWeights.recovery_upper N d

theorem recovery_limit (d : ℕ) :
    Tendsto (fun N => trialProb N (fun f => samePartition d (chooseWeights f) f))
      atTop (nhds 0) := by
  exact VoteWeights.recovery_limit d

theorem relative_recovery (d : ℕ) :
    Tendsto (fun N => trialProb N (fun f => samePartition d (chooseWeights f) f) / (9/10)^N)
      atTop (nhds 1) := by
  exact VoteWeights.relative_recovery d

theorem strict_pair (v : Fin 2 → Vote) :
    (eligibleVotes v < 2 * yesVotes v ↔ 0 < yesVotes v ∧ yesVotes v = eligibleVotes v) := by
  exact VoteWeights.strict_pair v

theorem strict_mask {m r : ℕ} (fragment : Fin m → Option (Fin r)) (x y : Fin 2 × Fin m) :
    let second := if fragment x.2 = none ∨ fragment y.2 = none then Vote.abstain
      else if x.1 = y.1 ∧ fragment x.2 = fragment y.2 then Vote.yes else Vote.no
    let v := ![Vote.yes, second]
    (eligibleVotes v < 2 * yesVotes v ↔ permitted fragment x y) ∧
      ((0 < yesVotes v ∧ yesVotes v = eligibleVotes v) ↔ permitted fragment x y) := by
  exact VoteWeights.strict_mask fragment x y

theorem cvc_wcc_phase {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |(((Finset.univ.filter fun v => fragment m v = i).card : ℕ) : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop,
      |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => successProbability (fragment m) a b threshold) atTop
      (nhds (if ∀ i, critical ≤ a * (ρ + share i) then
         if b * (2 * ρ - ρ ^ 2) < c then 1
         else if b * (2 * ρ - ρ ^ 2) = c then 1 / 2 else 0
       else 0)) := by
  exact VoteWeights.cvc_wcc_phase several fragment a b c ρ critical share threshold a_pos b_nonneg c_pos abstain each total critical_gt critical_eq rounding log_threshold

theorem selected_wcc_phase {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |(((Finset.univ.filter fun v => fragment m v = i).card : ℕ) : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop,
      |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (out : (m : ℕ) → Finset (Link m) → Finset (Finset (Vert m)))
    (valid : ∀ m G, WCC G threshold univ (out m G)) :
    Tendsto (fun m => chance (pool (fragment m)) (edgeProb m a b)
      (fun G => out m G = univ.image (block m))) atTop
      (nhds (if ∀ i, critical ≤ a * (ρ + share i) then
         if b * (2 * ρ - ρ ^ 2) < c then 1
         else if b * (2 * ρ - ρ ^ 2) = c then 1 / 2 else 0
       else 0)) := by
  exact VoteWeights.selected_wcc_phase several fragment a b c ρ critical share threshold a_pos b_nonneg c_pos abstain each total critical_gt critical_eq rounding log_threshold out valid

theorem choose_from_votes {N : ℕ} (f g : Fin N → Trial)
    (votes : ∀ i, trialVotes (f i) = trialVotes (g i)) :
    chooseWeights f = chooseWeights g := by
  exact VoteWeights.choose_from_votes f g votes

theorem majority_recovery (N d : ℕ) :
    trialProb N (samePartition d ![1,1,1]) = (771/1000)^N := by
  exact VoteWeights.majority_recovery N d

theorem weighted_recovery (N d : ℕ) (hN : 0 < N) :
    (9/10 : ℝ)^N / 25 ≤ trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  exact VoteWeights.weighted_recovery N d hN

theorem strict_recovery_gain (N d : ℕ) (hN : 21 ≤ N) :
    trialProb N (samePartition d ![1,1,1]) <
      trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  exact VoteWeights.strict_recovery_gain N d hN

theorem selection_all {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) (good : α → Bool) :
    (∑ f : Fin N → α, if ∀ i, good (f i) = true then ∏ i, w (f i) else 0) =
      (∑ x, if good x then w x else 0)^N := by
  exact VoteWeights.selection_all N w good

theorem selection_lower {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) (good : α → Bool)
    (z : α → ℝ) (success : (Fin N → α) → Prop) (hN : 0 < N)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hs : ∀ f, (∀ i, good (f i) = true) → 0 < ∑ i, z (f i) → success f) :
    (∑ x, if good x then w x * z x else 0) * (∑ x, if good x then w x else 0)^(N-1) ≤
      (∑ f : Fin N → α, if success f then ∏ i, w (f i) else 0) := by
  exact VoteWeights.selection_lower N w good z success hN hw hz hs

theorem selection_error {α : Type} [Fintype α] (N : ℕ) (w z : α → ℝ) (D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hR : (∑ x, w x) = 1) (hD : (∑ x, w x * z x) = D) (hpos : 0 < D) :
    (∑ f : Fin N → α, if (∑ i, z (f i)) ≤ 0 then ∏ i, w (f i) else 0) ≤
      (√(1-D^2))^N := by
  exact VoteWeights.selection_error N w z D hw hz hR hD hpos

theorem selection_tilt {α : Type} [Fintype α] (N : ℕ) (w : α → ℝ) (good : α → Bool)
    (z : α → ℝ) (success : (Fin N → α) → Prop) (R D : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, |z x| ≤ 1)
    (hs : ∀ f, (∀ i, good (f i) = true) → 0 < ∑ i, z (f i) → success f)
    (hR : (∑ x, if good x then w x else 0) = R)
    (hD : (∑ x, if good x then w x * z x else 0) = D) (hpos : 0 < D) :
    R^N - (√(R^2-D^2))^N ≤
      (∑ f : Fin N → α, if success f then ∏ i, w (f i) else 0) := by
  exact VoteWeights.selection_tilt N w good z success R D hw hz hs hR hD hpos

theorem exact_recovery_gain (N d : ℕ) (hN : 5 ≤ N) :
    trialProb N (samePartition d ![1,1,1]) <
      trialProb N (fun f => samePartition d (chooseWeights f) f) := by
  exact VoteWeights.exact_recovery_gain N d hN

theorem exact_recovery_loss (N d : ℕ) (hN : 0 < N) (hsmall : N < 5) :
    trialProb N (fun f => samePartition d (chooseWeights f) f) <
      trialProb N (samePartition d ![1,1,1]) := by
  exact VoteWeights.exact_recovery_loss N d hN hsmall

theorem empty_chain_recovery (d : ℕ) :
    trialProb 0 (samePartition d ![1,1,1]) = 1 ∧
      trialProb 0 (fun f => samePartition d (chooseWeights f) f) = 1 := by
  exact VoteWeights.empty_chain_recovery d

end VoteWeightsChallenge
