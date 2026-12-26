module
public import CompartmentProfiles.Metric

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

lemma message_triangle {A : Type} [Fintype A] [Nonempty A] [MetricSpace A]
    (f : A → ℝ) (x y : A) : metricMessage f x ≤ metricMessage f y + dist x y := by
  obtain ⟨r,hr⟩ := min_at (fun r => f r + dist y r)
  unfold metricMessage
  rw [hr]
  exact (min_le_at _ r).trans (by linarith [dist_triangle x y r])

/-- `observe` No exterior assignment can decrease a metric envelope faster than the edit distance. -/
theorem envelope_triangle {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x y : J → A) :
    let table := fun t j => metricMessage (cost t j)
    scenario table x ≤ scenario table y + editSum x y := by
  let table := fun t j => metricMessage (cost t j)
  obtain ⟨t,ht⟩ := min_at (fun t => addSites (table t) y)
  change scenario table x ≤ scenario table y + editSum x y
  unfold scenario
  rw [ht]
  refine (min_le_at _ t).trans ?_
  unfold addSites editSum
  rw [← sum_add_distrib]
  exact sum_le_sum (fun j _ => message_triangle (cost t j) _ _)

/-- `observe` A single observed exterior sequence already realizes the value of the envelope. -/
theorem exterior_one_leaf {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x : J → A) :
    let table := fun t j => metricMessage (cost t j)
    finiteMinimum (fun y : J → A => scenario table y + editSum x y) = scenario table x := by
  exact le_antisymm ((min_le_at _ x).trans_eq (by simp [editSum]))
    (le_min_at _ fun y => envelope_triangle cost x y)

/-- `observe` Two equal observed exterior sequences realize the value at their common state. -/
theorem exterior_observes_envelope {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x : J → A) :
    let table := fun t j => metricMessage (cost t j)
    finiteMinimum (fun y : J → A => scenario table y + 2 * editSum x y) = scenario table x := by
  refine le_antisymm ((min_le_at _ x).trans_eq (by simp [editSum]))
    (le_min_at _ fun y => ?_)
  have hn : 0 ≤ editSum x y := sum_nonneg (fun _ _ => dist_nonneg)
  exact (envelope_triangle cost x y).trans (add_le_add_right (by linarith) _)

/-- `relax` A topology realizes the coordinate lower bound exactly when it minimizes every term. -/
theorem coordinate_relaxation {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    (table : T → J → A → ℝ) (x : J → A) :
    (∑ j, finiteMinimum (fun t => table t j (x j))) ≤ scenario table x ∧
      (scenario table x = (∑ j, finiteMinimum (fun t => table t j (x j))) ↔
        ∃ t, ∀ j, table t j (x j) = finiteMinimum (fun u => table u j (x j))) := by
  let g := fun j => finiteMinimum (fun u => table u j (x j))
  have hle (t : T) (j) (_ : j ∈ univ) : g j ≤ table t j (x j) := min_le_at _ t
  have low : (∑ j, g j) ≤ scenario table x := le_min_at _ fun t => sum_le_sum (hle t)
  refine ⟨low,?_,?_⟩
  · intro h
    obtain ⟨t,ht⟩ := min_at (fun t => addSites (table t) x)
    exact ⟨t,fun j => ((sum_eq_sum_iff_of_le (hle t)).mp (h.symm.trans ht) j (mem_univ j)).symm⟩
  · rintro ⟨t,ht⟩
    exact le_antisymm ((min_le_at _ t).trans_eq (sum_congr rfl fun j _ => ht j)) low

lemma profile_lb {A J : Type} [DecidableEq A] [Fintype J] (a : ℕ) (B : J → Finset A)
    (x : J → A) : a ≤ unitProfile a B x := Nat.le_add_right ..

lemma profile_zero {A J : Type} [DecidableEq A] [Fintype J] (a : ℕ) (B : J → Finset A)
    (x : J → A) : unitProfile a B x = a ↔ ∀ j, x j ∈ B j := by
  simp [unitProfile,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

lemma envelope_lb {A J T : Type} [DecidableEq A] [Fintype J] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (x : J → A) :
    minimumOffset offset ≤ unitEnvelope offset roots x :=
  le_min_at _ (fun t => (min_le_at offset t).trans (profile_lb _ _ x))

/-- `relax` Loss from fixing an internally optimal topology is bounded by the number of sites. -/
theorem local_choice_bound {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    [DecidableEq A] (offset : T → ℕ) (roots : T → J → Finset A)
    (selected : T) (h : offset selected = minimumOffset offset) (x : J → A) :
    unitEnvelope offset roots x ≤ unitProfile (offset selected) (roots selected) x ∧
      unitProfile (offset selected) (roots selected) x ≤
        unitEnvelope offset roots x + Fintype.card J := by
  refine ⟨min_le_at _ selected,?_⟩
  unfold unitProfile
  refine Nat.add_le_add (h.le.trans (envelope_lb _ _ x)) ?_
  exact (sum_le_sum (g := fun _ => 1) fun j _ => by split <;> omega).trans_eq (by simp)

end CompartmentProfilesProof
