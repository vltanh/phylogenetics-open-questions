import BinaryNCM.Bounds

namespace BinaryNCM

/-- The finite part of the proof minimizes actual extension counts, not an assumed
cherry-scoring formula. It includes the star and all ten one-cherry topologies. -/
private theorem score_certificate :
    triangleScore mpTree = 5 ∧ parsimony mpTree p34 = 1 ∧
    (∀ T : Topology, T ≠ mpTree →
      (6 ≤ triangleScore T ∧ 1 ≤ parsimony T p34) ∨
      (5 ≤ triangleScore T ∧ 2 ≤ parsimony T p34)) := by
  decide

/-- Theorem 1: the generating alignment has one MP tree among all 26 topologies. -/
theorem unique_mp (N : ℕ) (hN : 0 < N) :
    totalScore N mpTree = 5*N+1 ∧
      ∀ T : Topology, T ≠ mpTree → totalScore N mpTree < totalScore N T := by
  have hbase : totalScore N mpTree = 5*N+1 := by
    simp only [totalScore, score_certificate.1, score_certificate.2.1]
    omega
  refine ⟨hbase, ?_⟩
  intro T hT
  rcases score_certificate.2.2 T hT with h | h
  · have hm := Nat.mul_le_mul_left N h.1
    rw [hbase]
    unfold totalScore
    omega
  · have hm := Nat.mul_le_mul_left N h.1
    rw [hbase]
    unfold totalScore
    omega

/-- All constructed edge probabilities are either zero or u. -/
theorem witness_admissible (N : ℕ) (u : ℝ) (hu0 : 0 ≤ u) :
    AdmissibleAlignment u (witnessParams N u) (witnessLast u) := by
  constructor
  · intro i j k
    fin_cases j <;> fin_cases k <;>
      simp [witnessParams, splitParams, middleLeftParams, hu0]
  · intro k
    fin_cases k <;> simp [witnessLast, middleRightParams, hu0]

/-- Direct substitution in the seven-edge probability formula. -/
theorem witness_sites (u : ℝ) :
    siteProbability witnessTree p12 (splitParams u) = A u ∧
    siteProbability witnessTree p14 (middleLeftParams u) = D u ∧
    siteProbability witnessTree p24 (middleLeftParams u) = D u ∧
    siteProbability witnessTree p34 (middleRightParams u) = D u := by
  constructor
  · norm_num [siteProbability, witnessTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p12, splitParams, trans, branch, A] <;> ring
  constructor
  · norm_num [siteProbability, witnessTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p14, middleLeftParams, trans, branch, D] <;> ring
  constructor
  · norm_num [siteProbability, witnessTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p24, middleLeftParams, trans, branch, D] <;> ring
  · norm_num [siteProbability, witnessTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p34, middleRightParams, trans, branch, D] <;> ring

/-- Theorem 3: the witness has the stated, actually attained likelihood. -/
theorem witness_likelihood (N : ℕ) (u : ℝ) :
    likelihood witnessTree (witnessParams N u) (witnessLast u) = witnessValue N u := by
  obtain ⟨h0,h1,h2,h3⟩ := witness_sites u
  have hb (i : Fin N) : blockProbability witnessTree (witnessParams N u i) =
      A u * D u * D u := by
    dsimp [blockProbability, witnessParams]
    rw [h0, h1, h2]
  unfold likelihood
  simp_rw [hb]
  simpa [witnessLast, witnessValue] using congrArg
    (fun x => (A u * D u * D u)^N * x) h3

/-- The MP upper bound is attained by explicit NCM edge assignments. -/
theorem mp_attainment (N : ℕ) (u : ℝ) (hu0 : 0 ≤ u) :
    AdmissibleAlignment u (mpParams N u) (mpLast u) ∧
      likelihood mpTree (mpParams N u) (mpLast u) = upperValue N u := by
  constructor
  · constructor
    · intro i j k
      fin_cases j <;> fin_cases k <;>
        simp [mpParams, splitParams, crossFirstParams, crossSecondParams, hu0]
    · intro k
      fin_cases k <;> simp [mpLast, splitRightParams, hu0]
  · have h0 : siteProbability mpTree p12 (splitParams u) = A u := by
      norm_num [siteProbability, mpTree, leafOrder, leftActive, rightActive,
        character, pairLeaves, p12, splitParams, trans, branch, A] <;> ring
    have h1 : siteProbability mpTree p14 (crossFirstParams u) = B u := by
      norm_num [siteProbability, mpTree, leafOrder, leftActive, rightActive,
        character, pairLeaves, p14, crossFirstParams, trans, branch, B] <;> ring
    have h2 : siteProbability mpTree p24 (crossSecondParams u) = B u := by
      norm_num [siteProbability, mpTree, leafOrder, leftActive, rightActive,
        character, pairLeaves, p24, crossSecondParams, trans, branch, B] <;> ring
    have h3 : siteProbability mpTree p34 (splitRightParams u) = A u := by
      norm_num [siteProbability, mpTree, leafOrder, leftActive, rightActive,
        character, pairLeaves, p34, splitRightParams, trans, branch, A] <;> ring
    have hb (i : Fin N) : blockProbability mpTree (mpParams N u i) =
        A u * B u * B u := by
      dsimp [blockProbability, mpParams]
      rw [h0, h1, h2]
    unfold likelihood
    simp_rw [hb]
    simpa [mpLast, upperValue] using congrArg
      (fun x => (A u * B u * B u)^N * x) h3

/-- The denominator is an upper bound on every NCM parameter choice on the MP tree. -/
theorem ratio_identity (N : ℕ) (u : ℝ) :
    witnessValue N u = upperValue N u * ratio N u := by
  have hd : D u = A u * u * bonus u := by unfold D A bonus; ring
  have hb : A u * D u * D u = (A u * B u * B u) * (bonus u * bonus u) := by
    unfold A B D bonus
    ring
  unfold witnessValue upperValue ratio
  rw [hb, mul_pow, hd]
  ring

theorem ratio_power (N : ℕ) (u : ℝ) : ratio N u = u * bonus u^(2*N+1) := by
  unfold ratio
  rw [pow_add, pow_one, pow_mul]
  rw [show bonus u^2 = bonus u * bonus u by ring]
  ring

/-- Theorem 4, criterion: a certified strict conflict. It quantifies over separate edge
parameters for every single column, and does not assume a likelihood optimizer. -/
theorem strict_conflict (N : ℕ) (u : ℝ) (hN : 0 < N)
    (hu0 : 0 < u) (hu : u ≤ 1/2) (hr : 1 < ratio N u) :
    (∀ T : Topology, T ≠ mpTree → totalScore N mpTree < totalScore N T) ∧
    AdmissibleAlignment u (witnessParams N u) (witnessLast u) ∧
    (∀ (p : AlignmentParams N) (last : EdgeParams), AdmissibleAlignment u p last →
      likelihood mpTree p last <
        likelihood witnessTree (witnessParams N u) (witnessLast u)) := by
  refine ⟨(unique_mp N hN).2, witness_admissible N u hu0.le, ?_⟩
  intro p last hp
  have hub := mp_likelihood_upper N u hu0.le hu p last hp
  have hpos : 0 < upperValue N u := by unfold upperValue A B; positivity
  have hstrict : upperValue N u < witnessValue N u := by
    rw [ratio_identity]
    nlinarith [mul_pos hpos (sub_pos.mpr hr)]
  rw [witness_likelihood]
  exact lt_of_le_of_lt hub hstrict

/-- There is a sufficiently long alignment for every u with a positive bonus.
This is the Archimedean step; no bounded search over alignment length is used. -/
theorem exists_conflicting_length (u : ℝ) (hu0 : 0 < u) (hc : 1 < bonus u) :
    ∃ N : ℕ, 0 < N ∧ 1 < ratio N u := by
  have hc0 : 0 < bonus u := by linarith
  have hb : 1 < bonus u * bonus u := by nlinarith
  have hb0 : 0 ≤ bonus u * bonus u := le_of_lt (lt_trans zero_lt_one hb)
  have ha : 0 < u * bonus u := mul_pos hu0 hc0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (u * bonus u)) hb
  have hfirst : 1 < (u * bonus u) * (bonus u * bonus u)^n := by
    have h := (div_lt_iff₀ ha).mp hn
    nlinarith
  have hpow : (bonus u * bonus u)^n ≤ (bonus u * bonus u)^(n+1) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg hb0 n) (sub_nonneg.mpr hb.le)]
  refine ⟨n+1, by omega, ?_⟩
  unfold ratio
  exact lt_of_lt_of_le hfirst (mul_le_mul_of_nonneg_left hpow ha.le)

/-- Theorem 4: uniform strict conflict for 0<u<1-1/sqrt(2), stated without radicals. -/
theorem uniform_conflict (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1/2)
    (hc : 1 < 2*(1-u)^2) :
    ∃ N : ℕ, 0 < N ∧
      (∀ T : Topology, T ≠ mpTree → totalScore N mpTree < totalScore N T) ∧
      AdmissibleAlignment u (witnessParams N u) (witnessLast u) ∧
      (∀ (p : AlignmentParams N) (last : EdgeParams), AdmissibleAlignment u p last →
        likelihood mpTree p last <
          likelihood witnessTree (witnessParams N u) (witnessLast u)) := by
  obtain ⟨N,hN,hr⟩ := exists_conflicting_length u hu0 hc
  exact ⟨N,hN,strict_conflict N u hN hu0 hu hr⟩

/-- Theorem 5: seven sites suffice at the rational edge bound 1/8. -/
theorem seven_site_conflict :
    (∀ T : Topology, T ≠ mpTree → totalScore 2 mpTree < totalScore 2 T) ∧
    AdmissibleAlignment (1/8) (witnessParams 2 (1/8)) (witnessLast (1/8)) ∧
    (∀ (p : AlignmentParams 2) (last : EdgeParams), AdmissibleAlignment (1/8) p last →
      likelihood mpTree p last <
        likelihood witnessTree (witnessParams 2 (1/8)) (witnessLast (1/8))) := by
  apply strict_conflict 2 (1/8) (by norm_num) (by norm_num) (by norm_num)
  norm_num [ratio, bonus]

/-- Exact arithmetic in the seven-site example. -/
theorem seven_site_values :
    totalScore 2 mpTree = 11 ∧ totalScore 2 witnessTree = 12 ∧
    upperValue 2 (1/8) = 1/1099511627776 ∧
    witnessValue 2 (1/8) = 282475249/295147905179352825856 ∧
    ratio 2 (1/8) = 282475249/268435456 := by
  norm_num [totalScore, triangleScore, parsimony, extensionScore, change,
    mpTree, witnessTree, leafOrder, leftActive, rightActive, character,
    pairLeaves, p12, p14, p24, p34, upperValue, witnessValue, A, B, D, ratio, bonus]

end BinaryNCM
