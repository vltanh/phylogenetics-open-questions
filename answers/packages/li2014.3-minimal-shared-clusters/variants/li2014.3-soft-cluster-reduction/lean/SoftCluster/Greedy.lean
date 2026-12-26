import SoftCluster.Exchange
import SoftCluster.Quotient
import SoftCluster.GreedyDefs

/-! Global optimality of every minimal-cluster contraction sequence.
Source-reviewed draft only; no compilation is claimed. -/
noncomputable section
namespace SoftCluster
universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

theorem stable_univ (F : Finset (Finset α)) : Stable F Finset.univ := by
  intro C _
  exact Or.inr (Or.inl (Finset.subset_univ _))

theorem minimum_is_minimal {F : Finset (Finset α)} {A : Finset α}
    (h : MinimumNontrivial F A) : MinimalNontrivial F A := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro B hB hcard hsub
  exact Finset.eq_of_subset_of_card_le hsub (h.2.2 B hB hcard)

theorem minimal_exists (F : Finset (Finset α)) (hcard : 2 ≤ Fintype.card α) :
    ∃ A, MinimalNontrivial F A := by
  classical
  let S : Finset (Finset α) := Finset.univ.filter
    (fun A => Stable F A ∧ 2 ≤ A.card)
  have hS : S.Nonempty := ⟨Finset.univ, by simp [S, stable_univ F, hcard]⟩
  obtain ⟨A, hA, hmin⟩ := S.exists_min_image Finset.card hS
  have hp : Stable F A ∧ 2 ≤ A.card := (Finset.mem_filter.mp hA).2
  refine ⟨A, minimum_is_minimal ⟨hp.1, hp.2, ?_⟩⟩
  intro B hB hsize
  exact hmin B (by simp [S, hB, hsize])

private theorem one_taxon_optimum (F : Finset (Finset α))
    (single : Fintype.card α = 1) :
    MaximumHierarchy F {Finset.univ} ∧
      ({Finset.univ} : Finset (Finset α)).card = Fintype.card α := by
  have hU : (Finset.univ : Finset α).card = 1 := by simpa using single
  have hne : (Finset.univ : Finset α) ≠ ∅ := by
    intro he; rw [he] at hU; simp at hU
  have hsingle : ∀ a : α, ({a} : Finset α) = Finset.univ := by
    intro a
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hU]
  have hadm : Admissible F {Finset.univ} := by
    refine ⟨⟨?_, by simp, ?_⟩, ?_, ?_⟩
    · intro B hB C hC
      have hB' := Finset.mem_singleton.mp hB
      have hC' := Finset.mem_singleton.mp hC
      rw [hB', hC']
      exact compatible_refl _
    · intro a
      simpa only [hsingle a] using
        (Finset.mem_singleton_self (Finset.univ : Finset α))
    · simpa only [Finset.mem_singleton] using Ne.symm hne
    · intro C hC
      have hc := Finset.mem_singleton.mp hC
      rw [hc]
      exact stable_univ F
  refine ⟨⟨hadm, ?_⟩, by simp [single]⟩
  intro K hK
  apply Finset.card_le_card
  intro C hC
  apply Finset.mem_singleton.mpr
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hn : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he; exact hK.2.1 (he ▸ hC))
  have hp := Finset.card_pos.mpr hn
  omega

/-- Every completed greedy run attains the global maximum number of
nontrivial compatible hierarchy clusters. This includes every tie-breaking
choice, not just a particular minimum-cardinality implementation. -/
theorem greedy_run_optimal {F : Finset (Finset α)} {k : ℕ}
    (run : GreedyRun F k) :
    ∃ H, MaximumHierarchy F H ∧ H.card = Fintype.card α + k := by
  induction run with
  | stop F single =>
      have h := one_taxon_optimum F single
      exact ⟨{Finset.univ}, h.1, by simpa using h.2⟩
  | @step β instD instF F A hA k tail ih =>
      obtain ⟨Hq, hHq, hcard⟩ := ih
      have hlift := lift_admissible F A hA Hq hHq.1
      refine ⟨liftHierarchy A Hq, ⟨hlift.1, ?_⟩, ?_⟩
      · intro H hH
        obtain ⟨K, hK, hAK, hHK⟩ := minimal_exchange F H hH A hA
        have hquot := quotient_admissible F K hK A hA hAK
        have hbound := hHq.2 (projectHierarchy A K) hquot.1
        have hKcard := hquot.2
        have hLcard := hlift.2.2
        omega
      · have hLcard := hlift.2.2
        have htaxa := quotient_card A
        omega

/-- A completed minimal-cluster sequence exists on every nonempty finite
taxon set; strict quotient-cardinality decrease supplies termination. -/
theorem greedy_run_exists [Nonempty α] (F : Finset (Finset α)) :
    ∃ k, GreedyRun F k := by
  have go : ∀ n : ℕ, ∀ (β : Type u) [DecidableEq β] [Fintype β],
      Fintype.card β = n → 0 < n → ∀ G : Finset (Finset β),
        ∃ k, GreedyRun G k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro β instD instF hsize hpos G
        by_cases hs : n = 1
        · exact ⟨0, GreedyRun.stop G (hsize.trans hs)⟩
        · have hlarge : 2 ≤ Fintype.card β := by omega
          obtain ⟨A, hA⟩ := minimal_exists G hlarge
          have hlt : Fintype.card (Quotient A) < n := by
            rw [← hsize]
            exact quotient_card_lt A hA.2.1
          have hpositive : 0 < Fintype.card (Quotient A) := Fintype.card_pos
          obtain ⟨k, hr⟩ := ih (Fintype.card (Quotient A)) hlt
            (Quotient A) rfl hpositive (quotientFamily A G)
          exact ⟨k + 1, GreedyRun.step G A hA hr⟩
  exact go (Fintype.card α) α rfl Fintype.card_pos F

/-- All completed greedy runs have the same maximum length. -/
theorem greedy_lengths_equal {F : Finset (Finset α)} {k l : ℕ}
    (first : GreedyRun F k) (second : GreedyRun F l) : k = l := by
  obtain ⟨H, hH, hcardH⟩ := greedy_run_optimal first
  obtain ⟨K, hK, hcardK⟩ := greedy_run_optimal second
  have hle := hH.2 K hK.1
  have hge := hK.2 H hH.1
  omega

end SoftCluster
