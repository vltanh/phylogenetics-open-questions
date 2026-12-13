import VoteWeights.Defs

open Filter VoteWeights
open scoped BigOperators Classical

namespace VoteWeightsChallenge

theorem unweighted_two_voters (v : Fin 2 → Vote) (constrained : Bool) :
    majority constrained v ↔ ∃ i, v i = Vote.yes := by
  have le : eligibleVotes v ≤ 2 := by
    simpa [eligibleVotes] using (Finset.card_filter_le (Finset.univ : Finset (Fin 2))
      (fun i => v i ≠ Vote.abstain))
  have pos : 0 < yesVotes v ↔ ∃ i, v i = Vote.yes := by
    simp [yesVotes,Finset.card_pos,Finset.Nonempty]
  rw [←pos]
  unfold majority
  exact ⟨And.left,fun h => ⟨h,by split <;> omega⟩⟩

theorem posterior_edge_odds {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (p : π ∈ Set.Ioo 0 1) (covers : ∀ i, q i ∈ Set.Ioo 0 1)
    (accuracy : ∀ i, r i ∈ Set.Ioo 0 1) :
    voteOdds π q r v = (π / (1 - π)) * (∏ i : Fin k, accuracyOdds (r i) (v i)) := by
  unfold voteOdds voteMass
  rw [mul_div_mul_comm,← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h := (covers i).1.ne'
  have h' := sub_ne_zero.mpr (covers i).2.ne'
  cases v i <;> simp [condVote,accuracyOdds,h,h',mul_div_mul_left]

theorem agreement_factorization {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (i j : Fin k) (distinct : i ≠ j) :
    pairMoment π q r i j = (q i * (2 * r i - 1)) * (q j * (2 * r j - 1)) := by
  let u := fun a => q a * (2 * r a - 1)
  have table : (Finset.univ : Finset Vote) = {Vote.no, Vote.abstain, Vote.yes} := by
    ext v
    cases v <;> simp
  have moment (y : Bool) :
      ∑ v : Fin k → Vote, voteMass q r y v * voteValue (v i) * voteValue (v j) =
        u i * u j := by
    let g := fun (a : Fin k) (v : Vote) =>
      condVote (q a) (r a) y v * (if a = i then voteValue v else 1) *
        (if a = j then voteValue v else 1)
    have split (v : Fin k → Vote) : voteMass q r y v * voteValue (v i) * voteValue (v j) =
        ∏ a, g a (v a) := by
      simp only [g,Finset.prod_mul_distrib,Finset.prod_ite_eq',voteMass,Finset.mem_univ,ite_true]
    let z := fun a => if y then u a else -u a
    have factor (a) : ∑ v, g a v =
        (if a = i then z a else 1) * (if a = j then z a else 1) := by
      rw [table]
      by_cases ai : a = i
      · subst a
        cases y <;> simp [g,z,u,voteValue,condVote,distinct] <;> ring
      · by_cases aj : a = j
        · subst a
          cases y <;> simp [g,z,u,voteValue,condVote,ai] <;> ring
        · cases y <;> simp [g,z,voteValue,condVote,ai,aj] <;> ring
    simp_rw [split]
    rw [← Fintype.prod_sum (κ := fun _ => Vote) g]
    simp_rw [factor]
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq']
    cases y <;> simp [z]
  unfold pairMoment
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [mul_assoc] at moment
  rw [moment true,moment false]
  dsimp [u]
  ring

theorem cross_mask_count {m r : ℕ} (fragment : Fin m → Option (Fin r)) :
    crossPotential fragment = m ^ 2 -
      (Finset.univ.filter fun i => (fragment i).isSome = true).card ^ 2 := by
  classical
  let A := Finset.univ.filter fun i => (fragment i).isSome = true
  have h : (Finset.univ.filter fun e : Fin m × Fin m =>
      permitted fragment (0,e.1) (1,e.2)) = Finset.univ \ (A ×ˢ A) := by
    ext ⟨u,v⟩
    cases hu : fragment u <;> cases hv : fragment v <;> simp [permitted,A,hu,hv]
  unfold crossPotential
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_product]
  simp [A,sq]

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
  sorry

theorem vote_mean {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (i : Fin k) :
    (∑ v : Fin k → Vote, (π * voteMass q r true v +
       (1 - π) * voteMass q r false v) * voteValue (v i)) =
      (2 * π - 1) * (q i * (2 * r i - 1)) := by
  have table : (Finset.univ : Finset Vote) = {Vote.no, Vote.abstain, Vote.yes} := by
    ext v
    cases v <;> simp
  have moment (y : Bool) :
      ∑ v : Fin k → Vote, voteMass q r y v * voteValue (v i) =
        (if y then 1 else -1) * (q i * (2 * r i - 1)) := by
    let g := fun (a : Fin k) (v : Vote) =>
      condVote (q a) (r a) y v * (if a = i then voteValue v else 1)
    have split (v : Fin k → Vote) : voteMass q r y v * voteValue (v i) =
        ∏ a, g a (v a) := by
      simp only [g,Finset.prod_mul_distrib,Finset.prod_ite_eq',voteMass,Finset.mem_univ,ite_true]
    have factor (a) : ∑ v, g a v =
        (if a = i then (if y then 1 else -1) * (q a * (2 * r a - 1)) else 1) := by
      rw [table]
      by_cases ai : a = i <;> cases y <;> simp [g,voteValue,condVote,ai] <;> ring
    simp_rw [split]
    rw [← Fintype.prod_sum (κ := fun _ => Vote) g]
    simp_rw [factor]
    rw [Finset.prod_ite_eq']
    simp
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [moment true,moment false]
  simp
  ring

theorem pair_recovery (bias ui uj mi mj cij : ℝ)
    (hi : 0 < ui) (hj : uj ≠ 0) (unequal : bias ≠ 0)
    (ei : mi = bias * ui) (ej : mj = bias * uj) (eij : cij = ui * uj) :
    Real.sqrt (cij * mi / mj) = ui ∧ mi / ui = bias ∧ cij / ui = uj := by
  subst mi mj cij
  have h : ui * uj * (bias * ui) / (bias * uj) = ui ^ 2 := by
    field_simp
  rw [h,Real.sqrt_sq hi.le]
  exact ⟨rfl,by field_simp,by field_simp⟩

theorem balanced_pair_law (q r s : Fin 2 → ℝ)
    (h : (2*r 0-1)*(2*r 1-1) = (2*s 0-1)*(2*s 1-1)) (v : Fin 2 → Vote) :
    (voteMass q r true v + voteMass q r false v) / 2 =
      (voteMass q s true v + voteMass q s false v) / 2 := by
  simp only [voteMass,Fin.prod_univ_two]
  cases v 0 <;> cases v 1 <;> simp [condVote] <;>
    first | ring1 | linear_combination q 0 * q 1 / 2 * h | linear_combination -q 0 * q 1 / 2 * h

theorem unbalanced_recovery {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (i j : Fin k) (distinct : i ≠ j)
    (oriented : 0 < q i * (2 * r i - 1)) (informative : q j * (2 * r j - 1) ≠ 0)
    (bias : 2 * π - 1 ≠ 0) :
    let m := fun a => ∑ v : Fin k → Vote,
      (π * voteMass q r true v + (1 - π) * voteMass q r false v) * voteValue (v a)
    let w := Real.sqrt (pairMoment π q r i j * m i / m j)
    w = q i * (2 * r i - 1) ∧ m i / w = 2 * π - 1 ∧
      pairMoment π q r i j / w = q j * (2 * r j - 1) := by
  have out := pair_recovery _ _ _ _ _ _ oriented informative bias
    (vote_mean π q r i) (vote_mean π q r j) (agreement_factorization π q r i j distinct)
  dsimp only
  rw [out.1]
  exact ⟨rfl,out.2⟩

end VoteWeightsChallenge
