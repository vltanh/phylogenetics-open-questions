module

public import ConfidenceQDS.Placements

@[expose] public section
namespace ConfidenceQDS

theorem loss_by_slot {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) :
    totalLoss w y q a = ∑ s, mismatch (w s) (y s) (neighborhood q a s) := by
  unfold totalLoss
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]
  rfl

private theorem attained {T : Type*} [Fintype T] [Nonempty T] (f : T → ℝ) :
    ∃ t, f t = Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨t, ht, h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨t, le_antisymm (Finset.le_inf' _ _ h) (Finset.inf'_le f ht)⟩

theorem score_le_loss {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) (a : E → Placement) : localScore w y q ≤ totalLoss w y q a := by
  unfold totalLoss localScore
  rw [Fintype.sum_option]
  exact add_le_add le_rfl (Finset.sum_le_sum fun e _ =>
    Finset.inf'_le (blockLoss w y q e) (Finset.mem_univ (a e)))

theorem score_attained {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4)
    (q : Fin 3) : ∃ a : E → Placement, totalLoss w y q a = localScore w y q := by
  choose a ha using fun e => attained (blockLoss w y q e)
  refine ⟨a, ?_⟩
  unfold totalLoss localScore
  rw [Fintype.sum_option]
  exact congrArg (mismatch (w none) (y none) q.castSucc + ·)
    (Finset.sum_congr rfl fun e _ => ha e)

theorem minimum_exists {E : Type*} [Fintype E] (w : Slot E → ℝ) (y : Slot E → Fin 4) :
    ∃ q, IsMinimum w y q := by
  obtain ⟨q, _, h⟩ := Finset.exists_min_image Finset.univ (localScore w y) Finset.univ_nonempty
  exact ⟨q, fun r => h r (Finset.mem_univ r)⟩

theorem floor_attained {E : Type*} (w : Slot E → ℝ) :
    ∃ i : E → Fin 4, ∀ e, w (some (e, i e)) = floorWeight w (some e) := by
  choose i hi using fun e => attained (fun x => w (some (e,x)))
  exact ⟨i, hi⟩

theorem group_nonneg {E : Type*} (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement) (g : Option E) :
    0 ≤ groupCost w y q a g := by
  cases g with
  | none =>
    simp only [groupCost, mismatch]
    split
    · exact le_rfl
    exact hw _
  | some e =>
    unfold groupCost blockLoss
    apply Finset.sum_nonneg
    intro i _
    unfold mismatch
    split
    · exact le_rfl
    exact hw _

theorem group_difference {E : Type*} (w : Slot E → ℝ) (hw : ∀ j, 0 ≤ w j)
    (y : Slot E → Fin 4) (q r : Fin 3) (hne : q ≠ r) (a b : E → Placement)
    (g : Option E) :
    floorWeight w g ≤ groupCost w y q a g ∨ floorWeight w g ≤ groupCost w y r b g := by
  cases g with
  | none =>
    have hqr : q.castSucc ≠ r.castSucc := fun e => hne (Fin.castSucc_injective _ e)
    by_cases h : y none = q.castSucc
    · right
      simp [floorWeight, groupCost, mismatch, h, hqr]
    left
    simp [floorWeight, groupCost, mismatch, h]
  | some e =>
    obtain ⟨i, hi⟩ := placement_difference q r (a e) (b e) hne
    have h (t : Fin 3) (p : E → Placement) (hbad : y (some (e,i)) ≠ partner t (p e) i) :
        floorWeight w (some e) ≤ groupCost w y t p (some e) := by
      refine le_trans (Finset.inf'_le (fun j => w (some (e,j))) (Finset.mem_univ i)) ?_
      unfold groupCost blockLoss
      let f (j : Fin 4) := mismatch (w (some (e,j))) (y (some (e,j))) (partner t (p e) j)
      have hf (j : Fin 4) (_ : j ∈ Finset.univ) : 0 ≤ f j := by
        unfold f mismatch
        split
        · exact le_rfl
        exact hw _
      exact le_trans (by simp [f, mismatch, hbad]) (Finset.single_le_sum hf (Finset.mem_univ i))
    by_cases hb : y (some (e,i)) = partner q (a e) i
    · exact Or.inr (h r b (by rw [hb]; exact hi))
    exact Or.inl (h q a hb)

end ConfidenceQDS
