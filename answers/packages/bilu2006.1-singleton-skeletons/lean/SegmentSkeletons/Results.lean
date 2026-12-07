import SegmentSkeletons.Model

namespace SegmentSkeletons

open Finset
open scoped BigOperators

/-- A monotone region assignment that keeps eligible pairs together is constant on each SCC. -/
theorem region_is_finest {n k : ℕ} (I : Instance n k) (K : Alignment n) (ordered : Bool)
    (R : Column n → ℕ)
    (orders : ∀ X Y, baseArc I K ordered X Y → R X ≤ R Y)
    (keeps : ∀ u v, I.length u = 1 → I.length v = 1 →
      individuallyFeasible I K ordered u v → R {u} = R {v})
    (X Y : Column n)
    (there : Relation.TransGen (couplingArc I K ordered) X Y)
    (back : Relation.TransGen (couplingArc I K ordered) Y X) :
    R X = R Y := by
  have step (U V : Column n) (h : couplingArc I K ordered U V) : R U ≤ R V := by
    rcases h with arc | ⟨u,v,hu,hv,rfl,rfl,pair⟩
    · exact orders U V arc
    · exact (keeps u v hu hv pair).le
  have along {U V : Column n} (h : Relation.TransGen (couplingArc I K ordered) U V) : R U ≤ R V := by
    induction h with
    | single arc => exact step _ _ arc
    | tail _ arc prev => exact prev.trans (step _ _ arc)
  exact le_antisymm (along there) (along back)

private theorem feasible_more_exclusions {n k : ℕ} (I : Instance n k) {S : Column n}
    {F G : Finset (Pair n)} (sub : F ⊆ G) {A : Alignment n} (h : feasible I S G A) :
    feasible I S F A := by
  refine ⟨fun C hc => ?_, h.2⟩
  obtain ⟨inside, nonempty, clique⟩ := h.1 C hc
  refine ⟨inside, nonempty, fun u hu v hv ne => ?_⟩
  obtain ⟨hpair, avoids⟩ := mem_sdiff.mp (clique u hu v hv ne)
  exact mem_sdiff.mpr ⟨hpair, fun hf => avoids (sub hf)⟩

private theorem feasible_insert_exclusion {n k : ℕ} (I : Instance n k) {S : Column n}
    {F : Finset (Pair n)} {e : Pair n} {A : Alignment n}
    (h : feasible I S F A) (avoids : e ∉ usedPairs A) :
    feasible I S (insert e F) A := by
  refine ⟨fun C hc => ?_, h.2⟩
  obtain ⟨inside, nonempty, clique⟩ := h.1 C hc
  refine ⟨inside, nonempty, fun u hu v hv ne => ?_⟩
  obtain ⟨allowed, old⟩ := mem_sdiff.mp (clique u hu v hv ne)
  refine mem_sdiff.mpr ⟨allowed, ?_⟩
  intro blocked
  rcases mem_insert.mp blocked with same | elsewhere
  · subst e
    apply avoids
    have ordered : min u v < max u v := by
      rcases lt_or_gt_of_ne ne with uv | vu
      · simpa [min_eq_left uv.le, max_eq_right uv.le] using uv
      · simpa [min_eq_right vu.le, max_eq_left vu.le] using vu
    have both : min u v ∈ C ∧ max u v ∈ C := by
      rcases le_total u v with uv | vu
      · simpa [min_eq_left uv, max_eq_right uv] using And.intro hu hv
      · simpa [min_eq_right vu, max_eq_left vu] using And.intro hv hu
    exact mem_filter.mpr ⟨mem_univ _, ordered, List.any_eq_true.mpr ⟨C, hc, by simp [orderedPair,both.1,both.2]⟩⟩
  · exact old elsewhere

private theorem feasible_score_le {n k : ℕ} (I : Instance n k)
    {F : Finset (Pair n)} {A : Alignment n} (small : A ∈ words n) (legal : feasible I univ F A) :
    (score I A : Value) ≤ optimum I univ F := by
  classical
  unfold optimum
  exact Finset.le_sup (f := fun B => (score I B : Value)) (mem_filter.mpr ⟨small,legal⟩)

/-- A covering witness set makes the parent optimum the maximum child optimum. -/
theorem exhaustive_branch {n k : ℕ} (I : Instance n k)
    (F W : Finset (Pair n)) (_fresh : Disjoint F W)
    (exclusion : ∀ A, feasible I Finset.univ F A → ∃ e ∈ W, e ∉ usedPairs A) :
    optimum I Finset.univ F = W.sup (fun e => optimum I Finset.univ (insert e F)) := by
  classical
  apply le_antisymm
  · conv_lhs => unfold optimum
    apply Finset.sup_le
    intro A hA
    obtain ⟨small, legal⟩ := mem_filter.mp hA
    obtain ⟨e, he, avoids⟩ := exclusion A legal
    exact (feasible_score_le I small (feasible_insert_exclusion I legal avoids)).trans
      (Finset.le_sup (f := fun e => optimum I univ (insert e F)) he)
  · apply Finset.sup_le
    intro e _
    conv_lhs => unfold optimum
    apply Finset.sup_le
    intro A hA
    obtain ⟨small, legal⟩ := mem_filter.mp hA
    exact feasible_score_le I small (feasible_more_exclusions I (subset_insert _ _) legal)

/-- A precedence cycle excludes simultaneously keeping all of its column-identification edges. -/
theorem cycle_rank_obstruction {n m : ℕ} (arrival departure : Fin m → Segment n)
    (positive : 0 < m) (rank : Segment n → ℕ)
    (forward : ∀ i, rank (departure i) < rank (arrival (cyclicNext i))) :
    ∃ i, arrival i ≠ departure i ∧ rank (arrival i) ≠ rank (departure i) := by
  classical
  by_contra! same
  have equal (i : Fin m) : rank (arrival i) = rank (departure i) := by
    by_cases h : arrival i = departure i
    · rw [h]
    · exact same i h
  have nonempty : (univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0,positive⟩, mem_univ _⟩
  obtain ⟨i, _, maximal⟩ := exists_max_image univ (fun i => rank (arrival i)) nonempty
  exact (not_lt_of_ge (maximal _ (mem_univ (cyclicNext i)))) (by simpa [← equal i] using forward i)

end SegmentSkeletons
