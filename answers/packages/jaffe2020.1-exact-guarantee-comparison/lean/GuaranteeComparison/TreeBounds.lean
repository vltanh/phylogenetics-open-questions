import GuaranteeComparison.Geometry

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator

namespace GuaranteeComparison
namespace Branch

theorem down_bounds (δ η : ℝ) (hδ : 0 < δ) (hη : η < 1) (t : Branch) :
    t.Valid δ η → ∀ i, 0 < t.down i ∧ t.down i ≤ η := by
  induction t with
  | leaf w =>
      intro ht i
      exact ⟨hδ.trans_le ht.1, ht.2⟩
  | fork w l r il ir =>
      rintro ⟨hwδ, hwη, hl, hr⟩ i
      have hw0 : 0 < w := hδ.trans_le hwδ
      rcases i with i | i
      · obtain ⟨hi0, hiη⟩ := il hl i
        exact ⟨mul_pos hw0 hi0,
          (mul_le_mul_of_nonneg_left (hiη.trans hη.le) hw0.le).trans (by simpa using hwη)⟩
      · obtain ⟨hi0, hiη⟩ := ir hr i
        exact ⟨mul_pos hw0 hi0,
          (mul_le_mul_of_nonneg_left (hiη.trans hη.le) hw0.le).trans (by simpa using hwη)⟩

theorem kernel_symmetricZero (t : Branch) : SymmetricZero t.kernel := by
  induction t with
  | leaf w => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | fork w l r il ir =>
      constructor
      · intro i j
        rcases i with i | i <;> rcases j with j | j
        · exact il.1 i j
        · exact mul_comm _ _
        · exact mul_comm _ _
        · exact ir.1 i j
      · intro i
        rcases i with i | i
        · exact il.2 i
        · exact ir.2 i

theorem down_product_bounds (δ η : ℝ) (hδ : 0 < δ) (hη : η < 1)
    (l r : Branch) (hl : l.Valid δ η) (hr : r.Valid δ η)
    (i : l.Leaves) (j : r.Leaves) :
    0 < l.down i * r.down j ∧ l.down i * r.down j ≤ η ^ 2 := by
  obtain ⟨hi0, hiη⟩ := down_bounds δ η hδ hη l hl i
  obtain ⟨hj0, hjη⟩ := down_bounds δ η hδ hη r hr j
  exact ⟨mul_pos hi0 hj0, by
    simpa [pow_two] using mul_le_mul hiη hjη hj0.le (hi0.trans_le hiη).le⟩

theorem kernel_bounds (δ η : ℝ) (hδ : 0 < δ) (hη : η < 1) (t : Branch) :
    t.Valid δ η → ∀ i j, i ≠ j → 0 < t.kernel i j ∧ t.kernel i j ≤ η ^ 2 := by
  induction t with
  | leaf w =>
      intro ht i j hij
      exact (hij (show i = j from Subsingleton.elim (α := Unit) i j)).elim
  | fork w l r il ir =>
      rintro ⟨hwδ, hwη, hl, hr⟩ i j hij
      rcases i with i | i <;> rcases j with j | j
      · exact il hl i j (fun h => hij (congrArg Sum.inl h))
      · exact down_product_bounds δ η hδ hη l r hl hr i j
      · exact down_product_bounds δ η hδ hη r l hr hl i j
      · exact ir hr i j (fun h => hij (congrArg Sum.inr h))

@[simp] theorem mass_leaf (w : ℝ) : (Branch.leaf w).mass = w := by
  change (∑ _ : Unit, w) = w
  simp

@[simp] theorem mass_fork (w : ℝ) (l r : Branch) :
    (Branch.fork w l r).mass = w * (l.mass + r.mass) := by
  change (∑ i : l.Leaves ⊕ r.Leaves, (Branch.fork w l r).down i) = _
  erw [Fintype.sum_sum_type]
  simp [down, mass, Finset.mul_sum, mul_add]

theorem mass_lower (δ η : ℝ) (hδ : 1 / 2 ≤ δ) (t : Branch) :
    t.Valid δ η → δ ≤ t.mass := by
  induction t with
  | leaf w => intro ht; simpa using ht.1
  | fork w l r il ir =>
      rintro ⟨hwδ, hwη, hl, hr⟩
      have hlδ := il hl
      have hrδ := ir hr
      have hs : 1 ≤ l.mass + r.mass := by linarith
      have hw0 : 0 ≤ w := by linarith
      rw [mass_fork]
      exact hwδ.trans (by simpa using mul_le_mul_of_nonneg_left hs hw0)

theorem externalRow_fork_left (w : ℝ) (l r : Branch) (s : ℝ) (i : l.Leaves) :
    (Branch.fork w l r).externalRow s (.inl i) =
      l.externalRow (r.mass + w * s) i := by
  change (∑ j : l.Leaves ⊕ r.Leaves, (Branch.fork w l r).kernel _ j) + _ = _
  erw [Fintype.sum_sum_type]
  simp only [externalRow, kernel, down]
  rw [← Finset.mul_sum]
  dsimp [mass]
  ring

theorem externalRow_fork_right (w : ℝ) (l r : Branch) (s : ℝ) (i : r.Leaves) :
    (Branch.fork w l r).externalRow s (.inr i) =
      r.externalRow (l.mass + w * s) i := by
  change (∑ j : l.Leaves ⊕ r.Leaves, (Branch.fork w l r).kernel _ j) + _ = _
  erw [Fintype.sum_sum_type]
  simp only [externalRow, kernel, down]
  rw [← Finset.mul_sum]
  dsimp [mass]
  ring

theorem externalRow_lower (δ η : ℝ) (hδ : 1 / 2 ≤ δ) (t : Branch) :
    t.Valid δ η → ∀ s, 2 * δ ≤ s → ∀ i, 2 * δ ^ 2 ≤ t.externalRow s i := by
  have hδ0 : 0 < δ := by linarith
  induction t with
  | leaf w =>
      intro ht s hs i
      simp only [externalRow, kernel, down, Finset.sum_const_zero, zero_add]
      have hp := mul_le_mul ht.1 hs (by positivity : 0 ≤ 2 * δ) (hδ0.trans_le ht.1).le
      nlinarith
  | fork w l r il ir =>
      rintro ⟨hwδ, hwη, hl, hr⟩ s hs i
      have hw0 : 0 < w := hδ0.trans_le hwδ
      have hws : 2 * δ ^ 2 ≤ w * s := by
        have hp := mul_le_mul hwδ hs (by positivity : 0 ≤ 2 * δ) hw0.le
        nlinarith
      rcases i with i | i
      · rw [externalRow_fork_left]
        apply il hl (r.mass + w * s) _ i
        have hm := mass_lower δ η hδ r hr
        nlinarith [sq_nonneg δ]
      · rw [externalRow_fork_right]
        apply ir hr (l.mass + w * s) _ i
        have hm := mass_lower δ η hδ l hl
        nlinarith [sq_nonneg δ]

theorem cherry_or_leaf (δ η : ℝ) (hδ : 0 < δ) (t : Branch) :
    t.Valid δ η → (∃ w, t = .leaf w) ∨
      ∃ i j, i ≠ j ∧ δ ^ 2 ≤ t.kernel i j := by
  induction t with
  | leaf w => intro _; exact Or.inl ⟨w, rfl⟩
  | fork w l r il ir =>
      rintro ⟨hwδ, hwη, hl, hr⟩
      right
      rcases il hl with ⟨wl, rfl⟩ | ⟨i, j, hij, hvalue⟩
      · rcases ir hr with ⟨wr, rfl⟩ | ⟨i, j, hij, hvalue⟩
        · refine ⟨.inl (), .inr (), (by intro h; cases h), ?_⟩
          change δ ^ 2 ≤ wl * wr
          simpa [pow_two] using mul_le_mul hl.1 hr.1 hδ.le (hδ.trans_le hl.1).le
        · exact ⟨.inr i, .inr j, fun h => hij (Sum.inr.inj h), hvalue⟩
      · exact ⟨.inl i, .inl j, fun h => hij (Sum.inl.inj h), hvalue⟩

end Branch

namespace Tripod

theorem kernel_symmetricZero (T : Tripod) : SymmetricZero T.kernel :=
  Branch.kernel_symmetricZero _

theorem kernel_bounds (T : Tripod) (δ η : ℝ) (hδ : 0 < δ) (hη : η < 1)
    (hT : T.Valid δ η) (i j : T.Leaves) (hij : i ≠ j) :
    0 < T.kernel i j ∧ T.kernel i j ≤ η ^ 2 := by
  rcases hT with ⟨ha, hb, hc⟩
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · exact Branch.kernel_bounds δ η hδ hη T.first ha i j
      (fun h => hij (congrArg Sum.inl h))
  · simpa [kernel, Branch.kernel, Branch.down] using
      Branch.down_product_bounds δ η hδ hη T.first T.second ha hb i j
  · simpa [kernel, Branch.kernel, Branch.down] using
      Branch.down_product_bounds δ η hδ hη T.first T.third ha hc i j
  · simpa [kernel, Branch.kernel, Branch.down] using
      Branch.down_product_bounds δ η hδ hη T.second T.first hb ha i j
  · exact Branch.kernel_bounds δ η hδ hη T.second hb i j
      (fun h => hij (congrArg (fun x => Sum.inr (Sum.inl x)) h))
  · exact Branch.down_product_bounds δ η hδ hη T.second T.third hb hc i j
  · simpa [kernel, Branch.kernel, Branch.down] using
      Branch.down_product_bounds δ η hδ hη T.third T.first hc ha i j
  · exact Branch.down_product_bounds δ η hδ hη T.third T.second hc hb i j
  · exact Branch.kernel_bounds δ η hδ hη T.third hc i j
      (fun h => hij (congrArg (fun x => Sum.inr (Sum.inr x)) h))

theorem kernel_nonneg (T : Tripod) (δ η : ℝ) (hδ : 0 < δ) (hη : η < 1)
    (hT : T.Valid δ η) : ∀ i j, 0 ≤ T.kernel i j := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [(kernel_symmetricZero T).2 i]
  · exact (kernel_bounds T δ η hδ hη hT i j hij).1.le

theorem row_first (T : Tripod) (i : T.first.Leaves) :
    (∑ j, T.kernel (.inl i) j) =
      T.first.externalRow (T.second.mass + T.third.mass) i := by
  change (∑ j : T.first.Leaves ⊕ (T.second.Leaves ⊕ T.third.Leaves), T.kernel _ j) = _
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [kernel, Branch.kernel, Branch.down, Branch.externalRow, Branch.mass,
    Finset.mul_sum, mul_add]

theorem row_second (T : Tripod) (i : T.second.Leaves) :
    (∑ j, T.kernel (.inr (.inl i)) j) =
      T.second.externalRow (T.first.mass + T.third.mass) i := by
  change (∑ j : T.first.Leaves ⊕ (T.second.Leaves ⊕ T.third.Leaves), T.kernel _ j) = _
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [kernel, Branch.kernel, Branch.down, Branch.externalRow, Branch.mass,
    Finset.mul_sum, mul_add]
  ring

theorem row_third (T : Tripod) (i : T.third.Leaves) :
    (∑ j, T.kernel (.inr (.inr i)) j) =
      T.third.externalRow (T.first.mass + T.second.mass) i := by
  change (∑ j : T.first.Leaves ⊕ (T.second.Leaves ⊕ T.third.Leaves), T.kernel _ j) = _
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [kernel, Branch.kernel, Branch.down, Branch.externalRow, Branch.mass,
    Finset.mul_sum, mul_add]
  ring

theorem row_lower (T : Tripod) (δ η : ℝ) (hδ : 1 / 2 ≤ δ)
    (hT : T.Valid δ η) (i : T.Leaves) : 2 * δ ^ 2 ≤ ∑ j, T.kernel i j := by
  obtain ⟨ha, hb, hc⟩ := hT
  have hma := Branch.mass_lower δ η hδ T.first ha
  have hmb := Branch.mass_lower δ η hδ T.second hb
  have hmc := Branch.mass_lower δ η hδ T.third hc
  rcases i with i | (i | i)
  · rw [row_first]
    exact Branch.externalRow_lower δ η hδ T.first ha _ (by linarith) i
  · rw [row_second]
    exact Branch.externalRow_lower δ η hδ T.second hb _ (by linarith) i
  · rw [row_third]
    exact Branch.externalRow_lower δ η hδ T.third hc _ (by linarith) i

theorem opNorm_lower_large (T : Tripod) (δ η : ℝ) (hδ : 1 / 2 ≤ δ)
    (hT : T.Valid δ η) : 2 * δ ^ 2 ≤ ‖T.kernel‖ :=
  row_lower_le_opNorm _ _ (by positivity) (row_lower T δ η hδ hT)

theorem cherry (T : Tripod) (δ η : ℝ) (hδ : 0 < δ) (hT : T.Valid δ η) :
    ∃ i j : T.Leaves, i ≠ j ∧ δ ^ 2 ≤ T.kernel i j := by
  rcases T with ⟨a, b, c⟩
  obtain ⟨ha, hb, hc⟩ := hT
  rcases Branch.cherry_or_leaf δ η hδ a ha with ⟨wa, rfl⟩ | ⟨i, j, hij, hval⟩
  · rcases Branch.cherry_or_leaf δ η hδ b hb with ⟨wb, rfl⟩ | ⟨i, j, hij, hval⟩
    · rcases Branch.cherry_or_leaf δ η hδ c hc with ⟨wc, rfl⟩ | ⟨i, j, hij, hval⟩
      · refine ⟨.inl (), .inr (.inl ()), (by intro h; cases h), ?_⟩
        change δ ^ 2 ≤ wa * (1 * wb)
        simpa [pow_two] using mul_le_mul ha.1 hb.1 hδ.le (hδ.trans_le ha.1).le
      · exact ⟨.inr (.inr i), .inr (.inr j), fun h => hij (Sum.inr.inj (Sum.inr.inj h)), hval⟩
    · exact ⟨.inr (.inl i), .inr (.inl j), fun h => hij (Sum.inl.inj (Sum.inr.inj h)), hval⟩
  · exact ⟨.inl i, .inl j, fun h => hij (Sum.inl.inj h), hval⟩

theorem opNorm_lower_cherry (T : Tripod) (δ η : ℝ) (hδ : 0 < δ)
    (hT : T.Valid δ η) : δ ^ 2 ≤ ‖T.kernel‖ := by
  obtain ⟨i, j, hij, hval⟩ := cherry T δ η hδ hT
  exact hval.trans ((le_abs_self _).trans (abs_entry_le_opNorm _ i j))

end Tripod

end GuaranteeComparison
