module
public import CompartmentProfiles.Sharp

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

lemma independent_min {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    (c : ℝ) (w : I → A → ℝ) :
    finiteMinimum (fun x : I → A => c + ∑ i, w i (x i)) =
      c + ∑ i, finiteMinimum (w i) := by
  choose y hy using fun i => min_at (w i)
  exact le_antisymm ((min_le_at _ y).trans_eq (congrArg (c + ·)
    (sum_congr rfl fun i _ => (hy i).symm))) (le_min_at _ fun x =>
      add_le_add_right (sum_le_sum fun i _ => min_le_at _ (x i)) c)

/-- `eliminate` Independent compartment choices can be eliminated before the common exterior assignment. -/
theorem compartment_minima {X I A : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (base : X → ℝ) (cost : X → I → A → ℝ) :
    finiteMinimum (fun p : X × (I → A) => base p.1 + ∑ i, cost p.1 i (p.2 i)) =
      finiteMinimum (fun x => base x + ∑ i, finiteMinimum (cost x i)) := by
  simp_rw [← independent_min]
  refine le_antisymm (le_min_at _ fun x => le_min_at _ fun y => min_le_at _ (x,y))
    (le_min_at _ fun p => ?_)
  exact (min_le_at _ p.1).trans (min_le_at _ p.2)

lemma effective_clause {k : ℕ} (c : ℝ) (u : BlockSite k → Bool → ℝ) (x : ExternalWord k) :
    anchored (addClause c u) x = addClause c (effectiveTable u) x := by
  unfold anchored addClause addSites anchorCost effectiveTable
  simp_rw [add_assoc,← sum_add_distrib]
  exact independent_min c (fun j p => u j p + 2*(unitChange (x j) p:ℝ))

/-- `anchor` Optimizing the common neighbor of repeated exterior leaves preserves additive list size. -/
theorem anchored_envelope {k : ℕ} {L : Type} [Fintype L] [Nonempty L] (c : L → ℝ)
    (u : L → BlockSite k → Bool → ℝ) (x : ExternalWord k) :
    anchored (additiveEnvelope c u) x =
      additiveEnvelope c (fun l => effectiveTable (u l)) x := by
  have z (l) : addClause (c l) (effectiveTable (u l)) x = anchored (addClause (c l) (u l)) x :=
    (effective_clause ..).symm
  apply le_antisymm
  · refine le_min_at _ fun l => ?_
    rw [z]
    exact le_min_at _ fun y => (min_le_at _ y).trans (add_le_add_left (min_le_at _ l) _)
  · refine le_min_at _ fun y => ?_
    obtain ⟨l,hl⟩ := min_at (fun l => addClause (c l) (u l) y)
    refine (min_le_at _ l).trans ?_
    rw [z,additiveEnvelope,hl]
    exact min_le_at _ y

lemma effective_represented {k : ℕ} (a : Association k) :
    effectiveTable (representedCosts a) = representedCosts a := by
  funext j p
  unfold effectiveTable
  refine le_antisymm ((min_le_at _ p).trans_eq (by simp [unitChange])) (le_min_at _ fun q => ?_)
  by_cases hp : p = q
  · subst q; simp [unitChange]
  simp [unitChange,hp,representedCosts]
  split_ifs <;> norm_num

/-- `anchor` Two equal ordinary leaves realize each true binary score. -/
theorem anchor_recovery {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    anchored (fun y => (blockEnvelope y:ℝ)) x = blockEnvelope x := by
  have he := (additive_list_upper hk).2
  have h := anchored_envelope (fun _ => (blockFloor k:ℝ)) representedCosts x
  simp_rw [effective_represented] at h
  exact (congrArg (fun f => anchored f x) (funext he).symm).trans (h.trans (he x))

/-- `anchor` Approximation on actual two-leaf exteriors already forces the full exact list at small error. -/
theorem anchored_list_lower {k : ℕ} (hk : 0 < k) {L : Type} [Fintype L] [Nonempty L]
    (c : L → ℝ) (u : L → BlockSite k → Bool → ℝ) (ε : ℝ) (he : ε < 1/4)
    (h : ∀ x, |anchored (additiveEnvelope c u) x -
      anchored (fun y => (blockEnvelope y:ℝ)) x| ≤ ε) :
    3^k ≤ Fintype.card L := by
  simp_rw [anchored_envelope,anchor_recovery hk] at h
  exact additive_list_lower hk _ _ _ he h

end CompartmentProfilesProof
