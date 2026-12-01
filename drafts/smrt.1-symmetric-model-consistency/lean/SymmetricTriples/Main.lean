import SymmetricTriples.Boundary

open Set

namespace SymmetricTriples

/-- The topology conclusion for the genuine clock-model log likelihood. -/
theorem log_maximum_topology {q a b : ℝ} {w : PatternData ℝ} {c : Cherry}
    (hq : 2 ≤ q) (hw : FavoursAB q w) (hmax : IsLogMaximum q w c a b) :
    c = .ab ∧ b < a := by
  rcases hw with ⟨hac, hbc, hsignal⟩
  rcases hmax with ⟨hp, hm⟩
  have hba : b < a := by
    by_contra hn
    have hbeq : b = a := le_antisymm hp.2.1 (le_of_not_gt hn)
    subst b
    by_cases ha0 : a = 0
    · subst a
      obtain ⟨x, y, hxy, _, hbetter⟩ := saturated_improves hq hsignal
      have hbound := hm .ab x y hxy
      rw [star_score q w c 0] at hbound
      linarith
    · have ha : 0 < a := lt_of_le_of_ne hp.1 (Ne.symm ha0)
      obtain ⟨x, y, hxy, _, hbetter⟩ :=
        interior_star_improves hq ha hp.2.2 (by linarith)
      have hbound := hm .ab x y hxy
      rw [star_score q w c a] at hbound
      linarith
  refine ⟨?_, hba⟩
  have hwrong := resolved_wrong_loses hq hp hba hac hbc
  cases c with
  | ab => rfl
  | ac => have := hm .ab a b hp; linarith [hwrong.1]
  | bc => have := hm .ab a b hp; linarith [hwrong.2]

theorem maximum_gives_log_maximum {q a b : ℝ} {n : PatternData ℕ} {c : Cherry}
    (hq : 2 ≤ q) (ha1 : a < 1) (hmax : IsMaximum q n c a b) :
    IsLogMaximum q (realData n) c a b := by
  rcases hmax with ⟨hp, hm⟩
  have hp' : Params a b := ⟨hp.1, hp.2.1, ha1⟩
  refine ⟨hp', ?_⟩
  intro d x y hxy
  have hclosed : ClosedParams x y := ⟨hxy.1, hxy.2.1, hxy.2.2.le⟩
  have hlog := Real.log_le_log (likelihood_positive n d hq hxy) (hm d x y hclosed)
  simpa only [log_likelihood n d hq hxy, log_likelihood n c hq hp'] using hlog

/-- Every compactified clock-model ML optimum has the largest-count cherry,
under the stated observable positive-signal test. -/
theorem maximum_topology {q a b : ℝ} {n : PatternData ℕ} {c : Cherry}
    (hq : 2 ≤ q) (hw : FavoursAB q (realData n))
    (hmax : IsMaximum q n c a b) : c = .ab ∧ b < a := by
  by_cases ha : a < 1
  · exact log_maximum_topology hq hw (maximum_gives_log_maximum hq ha hmax)
  have haeq : a = 1 := le_antisymm hmax.1.2.2 (le_of_not_gt ha)
  subst a
  have hab : 0 < n.ab := by
    have h : (n.ac : ℝ) < n.ab := hw.1
    have : n.ac < n.ab := by exact_mod_cast h
    omega
  have hpTest : Params (1 / 2 : ℝ) 0 := by norm_num [Params]
  have hcTest : ClosedParams (1 / 2 : ℝ) 0 := by norm_num [ClosedParams]
  have hpositive : 0 < likelihood q n c 1 b :=
    lt_of_lt_of_le (likelihood_positive n .ab hq hpTest) (hmax.2 .ab _ _ hcTest)
  have hc : c = .ab := by
    cases c with
    | ab => rfl
    | ac => rw [(boundary_wrong_likelihood_zero q b n hab).1] at hpositive
            exact False.elim ((lt_irrefl 0) hpositive)
    | bc => rw [(boundary_wrong_likelihood_zero q b n hab).2] at hpositive
            exact False.elim ((lt_irrefl 0) hpositive)
  refine ⟨hc, ?_⟩
  by_contra hb
  have hbeq : b = 1 := le_antisymm hmax.1.2.1 (le_of_not_gt hb)
  rw [hbeq, star_one_likelihood_zero q n c hab] at hpositive
  exact (lt_irrefl 0) hpositive

instance : TopologicalSpace Cherry := ⊥
instance : DiscreteTopology Cherry := ⟨rfl⟩

theorem exists_maximum (q : ℝ) (n : PatternData ℕ) :
    ∃ c a b, IsMaximum q n c a b := by
  let K : Set (ℝ × ℝ) := {p | ClosedParams p.1 p.2}
  have hclosed : IsClosed K := by
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  have hsubset : K ⊆ Icc ((0 : ℝ), (0 : ℝ)) (1, 1) := by
    intro p hp
    rcases hp with ⟨hb, hba, ha⟩
    exact ⟨⟨le_trans hb hba, hb⟩, ⟨ha, le_trans hba ha⟩⟩
  have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hsubset
  let F : Cherry × (ℝ × ℝ) → ℝ := fun x => likelihood q n x.1 x.2.1 x.2.2
  have hcontinuous : Continuous F := by
    rw [continuous_prod_of_discrete_left]
    intro c
    cases c <;> dsimp [F, likelihood, orient, sameFactor, cherryFactor,
      otherFactor, distinctFactor] <;> fun_prop
  have hnonempty : ((univ : Set Cherry) ×ˢ K).Nonempty := by
    refine ⟨(.ab, (0, 0)), Set.mem_univ _, ?_⟩
    norm_num [K, ClosedParams]
  obtain ⟨⟨c, a, b⟩, hmem, hmax⟩ :=
    (isCompact_univ.prod hcompact).exists_isMaxOn hnonempty hcontinuous.continuousOn
  refine ⟨c, a, b, hmem.2, ?_⟩
  intro d x y hxy
  change F (d, (x, y)) ≤ F (c, (a, b))
  exact hmax (show (d, (x, y)) ∈ (univ : Set Cherry) ×ˢ K from ⟨Set.mem_univ d, hxy⟩)

end SymmetricTriples
