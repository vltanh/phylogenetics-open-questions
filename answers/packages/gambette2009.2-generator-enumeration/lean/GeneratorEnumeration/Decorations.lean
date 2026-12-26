module

public import GeneratorEnumeration.Defs

@[expose] public noncomputable section

namespace GeneratorEnumeration

open scoped Classical BigOperators

theorem moving_side_empty {ι α : Type*} [DecidableEq α] (σ : Equiv.Perm ι)
    (labels : ι → Finset α) (hdisjoint : ∀ i j, i ≠ j → Disjoint (labels i) (labels j))
    (hfix : ∀ i, labels (σ i) = labels i) (i : ι) (hmove : σ i ≠ i) :
    labels i = ∅ := by
  have hd := hdisjoint (σ i) i hmove
  rw [hfix] at hd
  exact (Finset.disjoint_self_iff_empty _).mp hd

theorem leaf_labels_on_side_cycle (f : Poly) (j n r : ℕ) (hj : 1 < j) :
    cycleP f j n r = if n = 0 ∧ j ∣ r then f 0 (r/j) else 0 := by
  simp [cycleP, ne_of_gt hj]

theorem fixed_count_average {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (MulAction.orbitRel.Quotient G X)] :
    ((∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ)) /
      (Fintype.card G : ℚ)) = Fintype.card (MulAction.orbitRel.Quotient G X) := by
  have hs := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have he := congrArg (fun n : ℕ => (n : ℚ)) hs
  push_cast at he
  rw [he, mul_div_cancel_right₀]
  exact_mod_cast Fintype.card_ne_zero

theorem two_sink_core_swap :
    preserves twoSinkCore twoSinkCore twoSinkSwap ∧
      twoSinkSwap 3 = 3 ∧ twoSinkSwap 4 = 4 ∧ twoSinkSwap 1 ≠ 1 := by
  refine ⟨⟨by decide, ?_⟩, by decide, by decide, by decide⟩
  have h : twoSinkCore.arcs.map (fun e => (twoSinkSwap e.1, twoSinkSwap e.2)) =
      [(0,2), (0,1), (2,3), (2,4), (1,3), (1,4)] := by decide
  change (twoSinkCore.arcs.map (fun e => (twoSinkSwap e.1, twoSinkSwap e.2))).Perm
    [(0,1), (0,2), (1,3), (1,4), (2,3), (2,4)]
  rw [h]
  exact (List.Perm.swap _ _ _).trans
    ((List.perm_append_comm (l₁ := [(2,3), (2,4)]) (l₂ := [(1,3), (1,4)])).append_left
      [(0,1), (0,2)])

private theorem card_sink_assignments : Fintype.card SinkAssignments = 2 := by
  norm_num [SinkAssignments, Fintype.card_perm, Nat.factorial_succ]

private theorem no_fixed_iff (a : TwoSinkAction) (f : SinkAssignments) :
    a.2 * f = f ↔ a.2 = 1 := by
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul f).symm)
  · intro h
    simp [h]

theorem fixed_sink_count (g : TwoSinkAction) :
    Fintype.card (fixedSinkAssignments g) = if g.2 = 1 then 2 else 0 := by
  classical
  by_cases hg : g.2 = 1
  · have he : fixedSinkAssignments g ≃ SinkAssignments :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, (no_fixed_iff g x).mpr hg⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simp [Fintype.card_congr he, card_sink_assignments, hg]
  · haveI : IsEmpty (fixedSinkAssignments g) :=
      ⟨fun ⟨x, hx⟩ => hg ((no_fixed_iff g x).mp hx)⟩
    simp [hg]

theorem two_sink_head_coefficient :
    (((∑ a : TwoSinkAction, (Fintype.card (fixedSinkAssignments a) : ℚ)) /
      (Fintype.card TwoSinkAction : ℚ)) / (2 : ℕ).factorial = 1/2) ∧
    ((Fintype.card (fixedSinkAssignments (1 : TwoSinkAction)) : ℚ) /
      (Fintype.card TwoSinkAction : ℚ) / (2 : ℕ).factorial = 1/4) := by
  have hgroup : Fintype.card TwoSinkAction = 4 := by
    change Fintype.card (SinkAssignments × SinkAssignments) = 4
    rw [Fintype.card_prod, card_sink_assignments]
  have hsum : (∑ a : TwoSinkAction, Fintype.card (fixedSinkAssignments a)) = 4 := by
    simp only [fixed_sink_count, TwoSinkAction, Fintype.sum_prod_type]
    have hinner :
        (∑ b : Equiv.Perm (Fin 2), if b = (1 : Equiv.Perm (Fin 2)) then 2 else 0) = 2 := by
      simp
    rw [show (∑ _ : Equiv.Perm (Fin 2), (∑ b : Equiv.Perm (Fin 2), if b = 1 then 2 else 0)) =
      ∑ _ : Equiv.Perm (Fin 2), (2 : ℕ) by simp [hinner]]
    simp [show Fintype.card (Equiv.Perm (Fin 2)) = 2 from card_sink_assignments]
  have hsum' := congrArg (fun n : ℕ => (n : ℚ)) hsum
  push_cast at hsum'
  rw [hgroup, hsum', fixed_sink_count]
  norm_num [Nat.factorial_succ]

theorem reduced_head_rank_bound (k : ℕ) (T : ReducedHeads) (hT : T.levelBound k) :
    T.totalRank ≤ k * (T.leaves - 1) := by
  have strong : T.totalRank + k ≤ k * T.leaves := by
    induction T with
    | leaf => simp [ReducedHeads.totalRank, ReducedHeads.leaves]
    | node arity headRank h children ih =>
      obtain ⟨hr, hchildren⟩ := hT
      have hc : (∑ i : Fin arity, ((children i).totalRank + k)) ≤
          ∑ i : Fin arity, (k * (children i).leaves) :=
        Finset.sum_le_sum fun i _ => ih i (hchildren i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
      have ha : 2*k ≤ ∑ _ : Fin arity, k := by
        let lo : Fin arity := ⟨0, by omega⟩
        let hi : Fin arity := ⟨1, by omega⟩
        have hne : lo ≠ hi := fun e => Nat.zero_ne_one (congrArg Fin.val e)
        have hsum : (∑ _ ∈ ({lo, hi} : Finset (Fin arity)), k) ≤ ∑ _ : Fin arity, k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact Nat.zero_le k)
        simpa [Finset.sum_pair hne, two_mul, lo, hi] using hsum
      simp only [ReducedHeads.totalRank, ReducedHeads.leaves]
      refine le_trans ?_ hc
      omega
  rw [Nat.mul_sub_left_distrib, mul_one]
  omega

end GeneratorEnumeration
