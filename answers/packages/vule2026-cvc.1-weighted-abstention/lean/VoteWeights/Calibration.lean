module

public import VoteWeights.Basic

public noncomputable section

namespace VoteWeights

open Finset

private theorem vote_table : (univ : Finset Vote) = {Vote.no, Vote.abstain, Vote.yes} := by
  ext v
  cases v <;> simp

theorem voteMass_sum {k : ℕ} (q r : Fin k → ℝ) (y : Bool) :
    ∑ v, voteMass q r y v = 1 := by
  have norm (i : Fin k) : ∑ v, condVote (q i) (r i) y v = 1 := by
    rw [vote_table]
    cases y <;> simp [condVote] <;> ring
  unfold voteMass
  rw [← Fintype.prod_sum (κ := fun _ => Vote) (fun i => condVote (q i) (r i) y)]
  simp [norm]

theorem voteMass_nonneg {k : ℕ} (q r : Fin k → ℝ) (y : Bool) (v : Fin k → Vote)
    (covers : ∀ i, q i ∈ Set.Icc 0 1)
    (accuracy : ∀ i, 0 < q i → r i ∈ Set.Icc 0 1) :
    0 ≤ voteMass q r y v := by
  apply prod_nonneg
  intro i _
  rcases (covers i).1.eq_or_lt with zero | pos
  · cases v i <;> simp [condVote, ← zero]
  obtain ⟨a, b⟩ := accuracy i pos
  have misses := sub_nonneg.mpr (covers i).2
  have correct := mul_nonneg pos.le a
  have wrong := mul_nonneg pos.le (sub_nonneg.mpr b)
  cases v i <;> cases y <;> simp [condVote, misses, correct, wrong]

theorem vote_abs_mean {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (i : Fin k) :
    (∑ v : Fin k → Vote, (π * voteMass q r true v +
      (1 - π) * voteMass q r false v) * |voteValue (v i)|) = q i := by
  have moment (y : Bool) :
      ∑ v : Fin k → Vote, voteMass q r y v * |voteValue (v i)| = q i := by
    let g := fun (a : Fin k) (v : Vote) =>
      condVote (q a) (r a) y v * (if a = i then |voteValue v| else 1)
    have split (v : Fin k → Vote) :
        voteMass q r y v * |voteValue (v i)| = ∏ a, g a (v a) := by
      simp only [g, prod_mul_distrib, prod_ite_eq', voteMass, mem_univ, ite_true]
    have factor (a) : ∑ v, g a v = if a = i then q a else 1 := by
      rw [vote_table]
      by_cases ai : a = i <;> cases y <;> simp [g, voteValue, condVote, ai] <;> ring
    simp_rw [split]
    rw [← Fintype.prod_sum (κ := fun _ => Vote) g]
    simp_rw [factor]
    rw [prod_ite_eq', ite_eq_left (mem_univ i)]
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [moment true, moment false]
  ring

private theorem supported_factors {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (covers : ∀ i, q i ∈ Set.Icc 0 1)
    (possible : 0 < π * voteMass q r true v + (1 - π) * voteMass q r false v)
    (i : Fin k) :
    (v i = Vote.abstain → 0 < 1 - q i) ∧ (v i ≠ Vote.abstain → 0 < q i) := by
  have impossible (h : ∀ y, condVote (q i) (r i) y (v i) = 0) : False := by
    have vanished (y : Bool) : voteMass q r y v = 0 := prod_eq_zero (mem_univ i) (h y)
    simp [vanished] at possible
  constructor
  · intro e
    apply lt_of_le_of_ne (sub_nonneg.mpr (covers i).2)
    intro hz
    exact impossible (fun _ => by rw [e, condVote, hz.symm])
  · intro e
    apply lt_of_le_of_ne (covers i).1
    intro hz
    apply impossible
    intro y
    cases hv : v i <;> simp [condVote, ← hz]
    exact (e hv).elim

theorem posterior_edge_odds_supported {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (prior : π ∈ Set.Ioo 0 1) (covers : ∀ i, q i ∈ Set.Icc 0 1)
    (accuracy : ∀ i, 0 < q i → r i ∈ Set.Ioo 0 1)
    (possible : 0 < π * voteMass q r true v + (1 - π) * voteMass q r false v) :
    0 < π * voteMass q r true v ∧ 0 < (1 - π) * voteMass q r false v ∧
      voteOdds π q r v = (π / (1 - π)) * ∏ i : Fin k, accuracyOdds (r i) (v i) := by
  have active := supported_factors π q r v covers possible
  have pos (y : Bool) : 0 < voteMass q r y v := by
    apply prod_pos
    intro i _
    by_cases h : v i = Vote.abstain
    · rw [h, condVote]
      exact (active i).1 h
    have hq := (active i).2 h
    have correct := mul_pos hq (accuracy i hq).1
    have wrong := mul_pos hq (sub_pos.mpr (accuracy i hq).2)
    cases hv : v i <;> cases y <;> simp [condVote, correct, wrong] <;>
      exact (h hv).elim
  refine ⟨mul_pos prior.1 (pos true), mul_pos (sub_pos.mpr prior.2) (pos false), ?_⟩
  unfold voteOdds voteMass
  rw [mul_div_mul_comm, ← prod_div_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases h : v i = Vote.abstain
  · rw [h, condVote, condVote, accuracyOdds, div_self ((active i).1 h).ne']
  have hq := ((active i).2 h).ne'
  cases hv : v i <;> simp [condVote, accuracyOdds, mul_div_mul_left, hq]
  exact (h hv).elim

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
  intro A B score
  obtain ⟨ha, hb, odds⟩ := posterior_edge_odds_supported π q r v prior covers accuracy possible
  have hp : 0 < π / (1 - π) := div_pos prior.1 (sub_pos.mpr prior.2)
  have hscore : Real.exp score = A / B := by
    change Real.exp score = voteOdds π q r v
    unfold score
    rw [Real.exp_add, Real.exp_log hp, sum_filter, Real.exp_sum, odds]
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases abstains : v i = Vote.abstain
    · simp [abstains, accuracyOdds]
    have hq := (supported_factors π q r v covers possible i).2 abstains
    have rpos := div_pos (accuracy i hq).1 (sub_pos.mpr (accuracy i hq).2)
    rw [ite_eq_left abstains]
    cases hv : v i <;> simp [voteValue, accuracyOdds, Real.exp_neg, Real.exp_log rpos]
  have good : 0 < A + B := possible
  refine ⟨⟨div_pos ha good, (div_lt_one good).mpr (lt_add_of_pos_right A hb)⟩, ?_⟩
  rw [Real.exp_neg, hscore, inv_div]
  have hA : 0 < A := ha
  have hB : 0 < B := hb
  field_simp

theorem posterior_optimal {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (possible : 0 < π * voteMass q r true v + (1 - π) * voteMass q r false v)
    (x : ℝ) (decision : Bool) :
    let A := π * voteMass q r true v
    let B := (1 - π) * voteMass q r false v
    let w := A / (A + B)
    let loss := fun t : ℝ => A * (1 - t)^2 + B * t^2
    loss w ≤ loss x ∧ (loss w = loss x ↔ x = w) ∧
      (if 1/2 ≤ w then B else A) ≤ (if decision then B else A) := by
  intro A B w loss
  have positive : 0 < A + B := possible
  have expand : loss x - loss w = (A + B) * (x - w)^2 := by
    unfold loss w
    field_simp
    ring
  have compare : 1/2 ≤ w ↔ B ≤ A := by
    unfold w
    rw [le_div_iff₀ positive]
    constructor <;> intro h <;> linarith
  refine ⟨sub_nonneg.mp ((mul_nonneg positive.le (sq_nonneg _)).trans expand.ge), ?_, ?_⟩
  · rw [eq_comm, ← sub_eq_zero, expand, mul_eq_zero, or_iff_right positive.ne', sq_eq_zero_iff,
      sub_eq_zero]
  · rw [if_congr compare rfl rfl]
    split <;> cases decision <;> simp <;> linarith

theorem all_abstain_excluded {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) :
    let v : Fin k → Vote := fun _ => Vote.abstain
    let A := π * voteMass q r true v
    let B := (1 - π) * voteMass q r false v
    eligibleVotes v = 0 ∧ (∀ constrained, ¬ majority constrained v) ∧
      (if 0 < eligibleVotes v then A / (A + B) else 0) = 0 ∧
      (0 < A + B → A / (A + B) = π) := by
  intro v A B
  have none : eligibleVotes v = 0 := by simp [eligibleVotes, v]
  refine ⟨none, ?_, by simp [none], ?_⟩
  · intro constrained
    simp [majority, yesVotes, v]
  · have total : A + B = voteMass q r true v := by
      simp only [A, B, voteMass, v, condVote]
      ring
    intro h
    rw [total] at h ⊢
    exact mul_div_cancel_right₀ π h.ne'

private theorem recover_from_anchor {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (i : Fin k)
    (w : ℝ) (pos : 0 < w) (anchor : w = q i * (2 * r i - 1)) :
    let mass := fun v : Fin k → Vote => π * voteMass q r true v + (1 - π) * voteMass q r false v
    let mean := ∑ v, mass v * voteValue (v i)
    let coverage := fun a => ∑ v, mass v * |voteValue (v a)|
    let strength := fun a => if a = i then w else pairMoment π q r i a / w
    (1 + mean / w) / 2 = π ∧ ∀ a, coverage a = q a ∧
      strength a = q a * (2 * r a - 1) ∧
      (0 < q a → (1 + strength a / coverage a) / 2 = r a) := by
  intro mass mean coverage strength
  constructor
  · have h : mean = (2 * π - 1) * w := by rw [anchor]; exact vote_mean π q r i
    rw [h, mul_div_cancel_right₀ _ pos.ne']
    ring
  · intro a
    have cover : coverage a = q a := vote_abs_mean π q r a
    have st : strength a = q a * (2 * r a - 1) := by
      unfold strength
      split
      next eq => rw [eq, anchor]
      next ne =>
        rw [agreement_factorization π q r i a (Ne.symm ne), ← anchor]
        field_simp
    refine ⟨cover, st, ?_⟩
    intro active
    rw [cover, st]
    field_simp
    ring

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
  intro mass mean coverage w strength
  have eq : w = q i * (2 * r i - 1) := by
    have ratio (x y z : ℝ) (hy : y ≠ 0) (hz : z ≠ 0) :
        (x * y) * (x * z) / (y * z) = x^2 := by
      field_simp
    unfold w
    rw [agreement_factorization π q r i j hij, agreement_factorization π q r i h hih,
      agreement_factorization π q r j h hjh, ratio _ _ _ informativeJ informativeH,
      Real.sqrt_sq oriented.le]
  exact ⟨eq, recover_from_anchor π q r i w (eq.symm ▸ oriented) eq⟩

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
  intro mass mean coverage w strength
  have eq : w = q i * (2 * r i - 1) :=
    (unbalanced_recovery π q r i j distinct oriented informative bias).1
  exact ⟨eq, recover_from_anchor π q r i w (eq.symm ▸ oriented) eq⟩

theorem balanced_pair_example :
    let q : Fin 2 → ℝ := fun _ => 1
    let r : Fin 2 → ℝ := ![9/10, 3/5]
    let s : Fin 2 → ℝ := ![7/10, 7/10]
    let v := ![Vote.yes, Vote.no]
    (∀ z : Fin 2 → Vote,
      (voteMass q r true z + voteMass q r false z) / 2 =
      (voteMass q s true z + voteMass q s false z) / 2) ∧
    voteOdds (1/2) q r v = 6 ∧ voteOdds (1/2) q s v = 1 := by
  intro q r s v
  refine ⟨balanced_pair_law q r s ?_, ?_, ?_⟩ <;>
    norm_num [voteOdds, voteMass, Fin.prod_univ_two, v, q, r, s, condVote]

theorem vote_fraction_example :
    let q : Fin 2 → ℝ := fun _ => 1
    let r : Fin 2 → ℝ := ![9/10, 3/5]
    let v := ![Vote.yes, Vote.no]
    let w := ![Vote.no, Vote.yes]
    yesVotes v = 1 ∧ yesVotes w = 1 ∧ eligibleVotes v = 2 ∧ eligibleVotes w = 2 ∧
      voteOdds (1/2) q r v = 6 ∧ voteOdds (1/2) q r w = 1/6 := by
  intro q r v w
  have counts : yesVotes v = 1 ∧ yesVotes w = 1 ∧ eligibleVotes v = 2 ∧ eligibleVotes w = 2 := by
    decide +kernel
  obtain ⟨a, b, c, d⟩ := counts
  refine ⟨a, b, c, d, ?_, ?_⟩ <;>
    norm_num [voteOdds, voteMass, Fin.prod_univ_two, v, w, q, r, condVote]

end VoteWeights
