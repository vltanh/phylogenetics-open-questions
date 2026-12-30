module

public import ConfidenceQDS.Scoring

@[expose] public section
namespace ConfidenceQDS

theorem budget_implies_unique {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) (hs : Separable w B) (y : Slot E → Fin 4)
    (q r : Fin 3) (hq : localScore w y q ≤ B) (hr : localScore w y r ≤ B) : q = r := by
  classical
  by_contra hne
  obtain ⟨a, ha⟩ := score_attained w y q
  obtain ⟨b, hb⟩ := score_attained w y r
  let s (g : Option E) := decide (floorWeight w g ≤ groupCost w y q a g)
  have h1 : splitMass w s true ≤ totalLoss w y q a := by
    apply Finset.sum_le_sum
    intro g _
    by_cases h : floorWeight w g ≤ groupCost w y q a g
    · simp [s, h]
    simpa [s, h] using group_nonneg w hw y q a g
  have h2 : splitMass w s false ≤ totalLoss w y r b := by
    apply Finset.sum_le_sum
    intro g _
    by_cases h : floorWeight w g ≤ groupCost w y q a g
    · simpa [s, h] using group_nonneg w hw y r b g
    simpa [s, h] using (group_difference w hw y q r hne a b g).resolve_left h
  rcases hs s with hl | hl
  · exact (not_le_of_gt hl) ((h1.trans_eq ha).trans hq)
  exact (not_le_of_gt hl) ((h2.trans_eq hb).trans hr)

theorem split_witness {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (q r : Fin 3) (hne : q ≠ r) (s : Option E → Bool) :
    ∃ (a : E → Placement) (y : Slot E → Fin 4),
      totalLoss w y q a = splitMass w s true ∧ totalLoss w y r a = splitMass w s false ∧
      y none < 3 ∧ ∀ e i, y (some (e,i)) ≠ i := by
  obtain ⟨x, hx⟩ := floor_attained w
  let a (e : E) := some (x e)
  let y : Slot E → Fin 4
    | none => if s none then r.castSucc else q.castSucc
    | some (e,i) => if s (some e) then partner r (a e) i else partner q (a e) i
  have hqr : q.castSucc ≠ r.castSucc := fun h => hne (Fin.castSucc_injective _ h)
  have hblock (i j : Fin 3) (hij : i ≠ j) (e : E) :
      (∑ k : Fin 4, mismatch (w (some (e,k))) (partner i (a e) k) (partner j (a e) k)) =
        floorWeight w (some e) := by
    rw [Finset.sum_eq_single (x e)]
    · have hne' := (single_difference i j (x e) (x e) hij).mpr rfl
      simp [mismatch, a, hne', hx]
    · intro k _ hn
      have heq := not_ne_iff.mp (mt (single_difference i j (x e) k hij).mp hn)
      simp [mismatch, a, heq]
    · simp
  refine ⟨a, y, ?_, ?_, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro g _
    cases g with
    | none => cases hh : s none <;> simp [groupCost, y, hh, mismatch, hqr.symm, floorWeight]
    | some e =>
      cases hh : s (some e)
      · simp [groupCost, blockLoss, y, hh, mismatch]
      · simpa only [groupCost, blockLoss, y, hh, ite_true] using hblock r q hne.symm e
  · apply Finset.sum_congr rfl
    intro g _
    cases g with
    | none => cases hh : s none <;> simp [groupCost, y, hh, mismatch, hqr, floorWeight]
    | some e =>
      cases hh : s (some e)
      · simpa [groupCost, blockLoss, y, hh] using hblock q r hne e
      · simp [groupCost, blockLoss, y, hh, mismatch]
  · simp only [y]
    split
    · exact r.isLt
    exact q.isLt
  intro e i
  simp only [y]
  split <;> exact partner_distinct _ _ _

theorem exact_budget_criterion {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) :
    Separable w B ↔
      ∀ (y : Slot E → Fin 4) (q r : Fin 3),
        localScore w y q ≤ B → localScore w y r ≤ B → q = r := by
  refine ⟨budget_implies_unique w hw B, ?_⟩
  intro hu s
  by_contra! h
  obtain ⟨a, y, hq, hr, _⟩ := split_witness w 0 1 (by decide) s
  have he := hu y 0 1 ((score_le_loss w y 0 a).trans (hq.le.trans h.1))
    ((score_le_loss w y 1 a).trans (hr.le.trans h.2))
  exact (by decide : (0 : Fin 3) ≠ 1) he

theorem half_mass {E : Type*} [Fintype E] (w : Slot E → ℝ) (B : ℝ)
    (h : 2 * B < ∑ g, floorWeight w g) : Separable w B := by
  intro s
  have he : splitMass w s true + splitMass w s false = ∑ g, floorWeight w g := by
    unfold splitMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    cases s g <;> simp
  by_contra! hn
  linarith [hn.1, hn.2]

theorem unit_mass {E : Type*} [Fintype E] :
    (∑ g : Option E, floorWeight (fun _ => 1) g) = (Fintype.card E : ℝ) + 1 := by
  rw [Fintype.sum_option]
  simp [floorWeight, add_comm]

end ConfidenceQDS
