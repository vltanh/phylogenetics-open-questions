import CompartmentProfiles.Defs

namespace CompartmentProfiles

noncomputable section

theorem metric_placeholder_iff {A : Type} [Fintype A] [Nonempty A] [MetricSpace A]
    (cost : A → ℝ) (S : Finset A) (hS : S.Nonempty) (c : ℝ) :
    (∀ p, metricMessage cost p = c + setDistance S hS p) ↔
      c = finiteMinimum cost ∧ S = rootSet cost ∧
      ∀ r, setDistance S hS r ≤ cost r - c := by
  sorry

theorem unit_root_set_exact {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (cost : A → ℕ) (p : A) :
    finiteMinimum (fun r => cost r + unitChange p r) =
      finiteMinimum cost + (if p ∈ rootSet cost then 0 else 1) := by
  sorry

theorem archetype_quartet_reversal (a b : Bool) :
    (∀ t, reversalExact a b t = (![6, 5, 6] : Fin 3 → ℕ) t) ∧
    (∀ t, reversalSingle a b t = (![4, 5, 6] : Fin 3 → ℕ) t) := by
  sorry

theorem exterior_observes_envelope {A J T : Type}
    [Fintype A] [Nonempty A] [MetricSpace A] [Fintype J] [DecidableEq J] [Fintype T] [Nonempty T]
    (cost : T → J → A → ℝ) (x : J → A) :
    let table := fun t j => metricMessage (cost t j)
    finiteMinimum (fun y : J → A => scenario table y + 2 * editSum x y) = scenario table x := by
  sorry

theorem coordinate_relaxation {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    (table : T → J → A → ℝ) (x : J → A) :
    (∑ j, finiteMinimum (fun t => table t j (x j))) ≤ scenario table x ∧
      (scenario table x = (∑ j, finiteMinimum (fun t => table t j (x j))) ↔
        ∃ t, ∀ j, table t j (x j) = finiteMinimum (fun u => table u j (x j))) := by
  sorry

theorem local_choice_bound {A J T : Type} [Fintype J] [Fintype T] [Nonempty T]
    [DecidableEq A] (offset : T → ℕ) (roots : T → J → Finset A)
    (selected : T) (h : offset selected = minimumOffset offset) (x : J → A) :
    unitEnvelope offset roots x ≤ unitProfile (offset selected) (roots selected) x ∧
      unitProfile (offset selected) (roots selected) x ≤
        unitEnvelope offset roots x + Fintype.card J := by
  sorry

theorem unit_box_criterion {A J T : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype J] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (h : ∀ t j, (roots t j).Nonempty)
    (a : ℕ) (B : J → Finset A) (hB : ∀ j, (B j).Nonempty) :
    (∀ x, unitEnvelope offset roots x = unitProfile a B x) ↔
      a = minimumOffset offset ∧ B = unionAtFloor offset roots ∧
      (∀ t, a + violations B (roots t) ≤ offset t) ∧
      (∀ x : J → A, ∃ t, offset t = a + violations B (roots t) ∧
        ∀ j, x j ∈ minimumBox B (roots t) j) := by
  sorry

theorem smallest_binary_coupling :
    freeTripleProfile false false = 2 ∧ freeTripleProfile false true = 2 ∧
      freeTripleProfile true false = 2 ∧ freeTripleProfile true true = 3 ∧
      ¬ ∃ (a : ℝ) (f g : Bool → ℝ),
        ∀ x y, (freeTripleProfile x y : ℝ) = a + f x + g y := by
  sorry

theorem private_block_scores {k : ℕ} (hk : 0 < k)
    (association desired : Fin k → Fin 3) :
    blockProfile association desired = blockFloor k +
      (Finset.univ.filter fun j => association j ≠ desired j).card := by
  sorry

theorem explicit_profile_list_requires_every_topology {k : ℕ} (hk : 0 < k)
    (kept : Finset (Fin k → Fin 3)) (hkept : kept.Nonempty)
    (h : ∀ desired, kept.inf' hkept (fun association => blockProfile association desired) =
      blockFloor k) :
    kept = Finset.univ ∧ kept.card = 3 ^ k := by
  sorry

end
end CompartmentProfiles
