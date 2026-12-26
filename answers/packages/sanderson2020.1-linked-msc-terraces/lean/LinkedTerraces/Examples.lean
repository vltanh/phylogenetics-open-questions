import LinkedTerraces.Anchors

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerraces

theorem two_row_likelihood (t : Fin 2 → ℝ) :
    likelihood separationCounts (lawVector (fun _ => 0) t) =
      (Real.exp (-(t 0)) / 3)^2 * (1 - 2 * Real.exp (-(t 1)) / 3)^2 := by
  norm_num [likelihood, separationCounts, lawVector, mscProbability, Fin.prod_univ_succ] <;> ring_nf <;> simp

theorem balanced_fixture_coordinates (x : Fin 2 → ℝ) :
    balancedFixture.mulVec x = fun _ => x 0 := by
  funext i
  norm_num [balancedFixture, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem ordered_fixture_coordinates (x : Fin 2 → ℝ) :
    orderedFixture.mulVec x 0 = x 0 ∧ orderedFixture.mulVec x 1 = x 0 + x 1 := by
  norm_num [orderedFixture, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem balanced_fixture_bound {x : Fin 2 → ℝ} (hx : Positive x) :
    likelihood separationCounts
      (lawVector (fun _ => 0) (balancedFixture.mulVec x)) ≤ 1 / 64 := by
  rw [two_row_likelihood, balanced_fixture_coordinates]
  let p := 1 - 2 * Real.exp (-(x 0)) / 3
  let q := Real.exp (-(x 0)) / 3
  have hp : 0 ≤ p := (msc_probability_positive (hx 0).le (0 : Fin 3) 0).le
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsum : p + 2 * q = 1 := by dsimp [p, q]; ring
  have hsq : (p + 2 * q)^2 = 1 := by rw [hsum]; norm_num
  have hpq : 0 ≤ p * q := mul_nonneg hp hq
  have hu : p * q ≤ 1 / 8 := by nlinarith [sq_nonneg (p - 2 * q), hsq]
  have hb := mul_nonneg (sub_nonneg.2 hu) (add_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hpq)
  change q^2 * p^2 ≤ 1 / 64
  nlinarith

theorem ordered_lengths_positive : Positive orderedLengths := by
  intro i
  exact Real.log_pos (by norm_num : (1 : ℝ) < 2)

theorem ordered_fixture_likelihood :
    likelihood separationCounts
      (lawVector (fun _ => 0) (orderedFixture.mulVec orderedLengths)) = 25 / 1296 := by
  rw [two_row_likelihood, (ordered_fixture_coordinates orderedLengths).1,
    (ordered_fixture_coordinates orderedLengths).2]
  norm_num [orderedLengths, neg_add, Real.exp_add, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- A supplied positive caterpillar setting uniformly beats every positive balanced setting. -/
theorem four_taxon_score_separation {x : Fin 2 → ℝ} (hx : Positive x) :
    likelihood separationCounts (lawVector (fun _ => 0) (balancedFixture.mulVec x)) <
      likelihood separationCounts (lawVector (fun _ => 0) (orderedFixture.mulVec orderedLengths)) := by
  rw [ordered_fixture_likelihood]
  exact (balanced_fixture_bound hx).trans_lt (by norm_num)

theorem four_taxon_profile_separation :
    profile separationCounts (fun _ => 0) balancedFixture <
      profile separationCounts (fun _ => 0) orderedFixture := by
  have hne : (likelihood separationCounts '' ProbabilityFamily (fun _ => 0) balancedFixture).Nonempty := by
    let x : Fin 2 → ℝ := fun _ => 1
    have hx : Positive x := fun _ => by norm_num
    exact ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩⟩
  have ha : profile separationCounts (fun _ => 0) balancedFixture ≤ 1 / 64 := by
    apply csSup_le hne
    rintro v ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact balanced_fixture_bound hx
  have hn : NonnegativeMatrix orderedFixture := by
    intro i e
    dsimp [orderedFixture]
    split_ifs <;> norm_num
  have hbounded : BddAbove (likelihood separationCounts ''
      ProbabilityFamily (fun _ => 0) orderedFixture) := by
    refine ⟨1, ?_⟩
    rintro v ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact (likelihood_bounds (fun _ => 0)
      (mulVec_nonnegative hn (fun e => (hx e).le)) separationCounts).2
  have hb : (25 : ℝ) / 1296 ≤ profile separationCounts (fun _ => 0) orderedFixture := by
    rw [← ordered_fixture_likelihood]
    apply le_csSup hbounded
    exact ⟨_, ⟨_, ⟨orderedLengths, ordered_lengths_positive, rfl⟩, rfl⟩, rfl⟩
  exact (ha.trans_lt (by norm_num : (1 : ℝ) / 64 < 25 / 1296)).trans_le hb

end LinkedTerraces
