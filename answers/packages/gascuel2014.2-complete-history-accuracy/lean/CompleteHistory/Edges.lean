import CompleteHistory.Exact

namespace CompleteHistory
open scoped BigOperators
noncomputable section

theorem xor_cancel_right (a b c : Bool) (h : Bool.xor a c = Bool.xor b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- With the leaves fixed, the complete endpoint-change record determines every hidden state. -/
theorem edgeRecord_injective (T : Tree) (o : Obs T) : Function.Injective (edgeRecord T o) := by
  induction T with
  | leaf =>
      intro h k _
      cases h; cases k; rfl
  | fork l r il ir =>
      intro h k heq
      have hel : edgeRecord l o.1 h.2.1 = edgeRecord l o.1 k.2.1 :=
        congrArg (fun z : EdgeRecord (.fork l r) => z.2.1) heq
      have her : edgeRecord r o.2 h.2.2 = edgeRecord r o.2 k.2.2 :=
        congrArg (fun z : EdgeRecord (.fork l r) => z.2.2) heq
      have hl : h.2.1 = k.2.1 := il o.1 hel
      have hr : h.2.2 = k.2.2 := ir o.2 her
      have hp : Bool.xor h.1 (rootState l o.1 h.2.1) =
          Bool.xor k.1 (rootState l o.1 k.2.1) :=
        congrArg (fun z : EdgeRecord (.fork l r) => z.1.1) heq
      rw [hl] at hp
      exact Prod.ext (xor_cancel_right h.1 k.1 _ hp) (Prod.ext hl hr)

open scoped Classical in
theorem edge_pointwise (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (o : Obs T) (record : EdgeRecord T) :
    (∑ h, if edgeRecord T o h = record then jointMass p T o h else 0) ≤ scoreMass p T o := by
  classical
  by_cases hex : ∃ h : Ext T, edgeRecord T o h = record
  · obtain ⟨h, hh⟩ := hex
    rw [← hh]
    simp only [(edgeRecord_injective T o).eq_iff]
    simpa using (pointwise_map p hp0 hp1 T o).1 h
  · have hnone : ∀ h : Ext T, edgeRecord T o h ≠ record := by
      intro h hh
      exact hex ⟨h, hh⟩
    simp only [if_neg (hnone _), Finset.sum_const_zero]
    have hq : 0 ≤ 1 - p := by linarith
    unfold scoreMass
    positivity

theorem complete_edges_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (T : Tree) :
    (∀ decoder : Obs T → EdgeRecord T,
      edgeSuccess p T decoder ≤ accuracy p (leaves T - 1)) ∧
    ∃ decoder : Obs T → EdgeRecord T,
      edgeSuccess p T decoder = accuracy p (leaves T - 1) := by
  classical
  have hq : 1 - p ≠ 0 := by linarith
  constructor
  · intro decoder
    rw [← bayesValue_eq_accuracy p hq T]
    exact Finset.sum_le_sum fun o _ => edge_pointwise p hp0 hp1 T o (decoder o)
  · obtain ⟨decoder, hd⟩ := (complete_history_optimal p hp0 hp1 T).2
    refine ⟨fun o => edgeRecord T o (decoder o), ?_⟩
    have he : edgeSuccess p T (fun o => edgeRecord T o (decoder o)) = success p T decoder := by
      unfold edgeSuccess success
      apply Finset.sum_congr rfl
      intro o _
      simp only [(edgeRecord_injective T o).eq_iff]
      simp
    exact he.trans hd

theorem randomized_edges_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (weights : Obs T → EdgeRecord T → ℝ)
    (hnonneg : ∀ o record, 0 ≤ weights o record)
    (hnormal : ∀ o, ∑ record, weights o record = 1) :
    randomizedEdgeSuccess p T weights ≤ accuracy p (leaves T - 1) := by
  classical
  have hq : 1 - p ≠ 0 := by linarith
  rw [← bayesValue_eq_accuracy p hq T]
  apply Finset.sum_le_sum
  intro o _
  calc
    (∑ record, weights o record *
        (∑ h, if edgeRecord T o h = record then jointMass p T o h else 0)) ≤
        ∑ record, weights o record * scoreMass p T o :=
      Finset.sum_le_sum fun record _ => mul_le_mul_of_nonneg_left
        (edge_pointwise p hp0 hp1 T o record) (hnonneg o record)
    _ = scoreMass p T o := by rw [← Finset.sum_mul, hnormal o, one_mul]

end
end CompleteHistory
