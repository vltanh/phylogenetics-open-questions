import PolytomyLoss.Algebra

namespace PolytomyLoss

universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

/-- No assignment costs less than the compressed summary. -/
theorem history_lower_bound {program : Program α} {incoming : Finset α} {cost : ℕ}
    (h : History program incoming cost) : program.summary.value incoming ≤ cost := by
  induction h with
  | terminal incoming =>
      simp [Program.summary, Summary.value, empty_edge_charge]
  | @split left right incoming kept toLeft cl cr hk ht hleft hright ihl ihr =>
      have hlocal := split_transition_lower left.summary right.summary incoming kept toLeft
      change (splitSummary left.summary right.summary).value incoming ≤ _
      omega
  | @duplicate dl dr left right incoming kept cl cr hk hleft hright ihl ihr =>
      have hlocal := dup_transition_lower left.summary right.summary dl dr incoming kept
      change (dupSummary dl dr left.summary right.summary).value incoming ≤ _
      omega

/-- Construct an optimum without enumerating incoming subsets. At a split,
route free species left when possible and otherwise right. At a duplication,
copy a free incoming set to both children. Any nonfree incoming set can be
lost as a single group on the incoming edge. -/
theorem history_attains (program : Program α) (incoming : Finset α) :
    History program incoming (program.summary.value incoming) := by
  induction program generalizing incoming with
  | terminal =>
      simpa [Program.summary, Summary.value, empty_edge_charge] using
        History.terminal incoming
  | split left right ihl ihr =>
      by_cases hf : incoming ⊆ left.summary.free ∪ right.summary.free
      · let toLeft := incoming ∩ left.summary.free
        have hlf : toLeft ⊆ left.summary.free := Finset.inter_subset_right
        have hli : toLeft ⊆ incoming := Finset.inter_subset_left
        have hrf : incoming \ toLeft ⊆ right.summary.free := by
          intro a ha
          rcases Finset.mem_sdiff.mp ha with ⟨hai, hal⟩
          rcases Finset.mem_union.mp (hf hai) with hl | hr
          · exact False.elim (hal (Finset.mem_inter.mpr ⟨hai, hl⟩))
          · exact hr
        have h := History.split (Finset.Subset.refl incoming) hli
          (ihl toLeft) (ihr (incoming \ toLeft))
        simpa [Program.summary, splitSummary, Summary.value, surcharge, hf, hlf, hrf] using h
      · have hne : incoming ≠ ∅ := by
          intro h
          subst incoming
          exact hf (Finset.empty_subset _)
        have h := History.split (left := left) (right := right)
          (incoming := incoming) (kept := ∅) (toLeft := ∅)
          (Finset.empty_subset _) (Finset.empty_subset _) (ihl ∅) (ihr ∅)
        simpa [Program.summary, splitSummary, Summary.value, surcharge, edgeCharge,
          hf, hne, Ne.symm hne, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | duplicate dl dr left right ihl ihr =>
      by_cases hf : incoming ⊆ chargedFree left.summary dl ∩ chargedFree right.summary dr
      · have hfl : incoming ⊆ chargedFree left.summary dl :=
          hf.trans Finset.inter_subset_left
        have hfr : incoming ⊆ chargedFree right.summary dr :=
          hf.trans Finset.inter_subset_right
        have hel := (chargedFree_absorb left.summary dl incoming).mpr hfl
        have her := (chargedFree_absorb right.summary dr incoming).mpr hfr
        have h := History.duplicate (Finset.Subset.refl incoming)
          (ihl (incoming ∪ dl)) (ihr (incoming ∪ dr))
        rw [hel, her] at h
        simpa [Program.summary, dupSummary, Summary.value, surcharge, hf] using h
      · have hne : incoming ≠ ∅ := by
          intro h
          subst incoming
          exact hf (Finset.empty_subset _)
        have h := History.duplicate (left := left) (right := right) (dl := dl) (dr := dr)
          (incoming := incoming) (kept := ∅) (Finset.empty_subset _)
          (by simpa using ihl dl) (by simpa using ihr dr)
        simpa [Program.summary, dupSummary, Summary.value, surcharge, edgeCharge,
          hf, hne, Ne.symm hne, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Exact optimization of the complete loss-assignment relation. -/
theorem summary_isLeast (program : Program α) (incoming : Finset α) :
    IsLeast {cost : ℕ | History program incoming cost} (program.summary.value incoming) := by
  constructor
  · exact history_attains program incoming
  · intro cost h
    exact history_lower_bound h

/-- Every incoming subset changes the empty-input optimum by at most one. -/
theorem uniform_one_surcharge (program : Program α) (incoming : Finset α) :
    program.summary.base ≤ program.summary.value incoming ∧
      program.summary.value incoming ≤ program.summary.base + 1 := by
  exact ⟨base_le_value _ _, value_le_base_add_one _ _⟩

/-- The zero-surcharge states form one principal down-set, represented by one
species set rather than an exponential table. -/
theorem zero_surcharge_iff (program : Program α) (incoming : Finset α) :
    program.summary.value incoming = program.summary.base ↔
      incoming ⊆ program.summary.free := by
  unfold Summary.value
  have h := surcharge_eq_zero_iff program.summary.free incoming
  constructor
  · intro heq
    apply h.mp
    omega
  · intro hs
    rw [h.mpr hs, Nat.add_zero]

end PolytomyLoss
