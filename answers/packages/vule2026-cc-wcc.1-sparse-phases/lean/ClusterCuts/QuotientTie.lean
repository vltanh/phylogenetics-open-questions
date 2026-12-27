module

public import ClusterCuts.QuotientGeneralDefs

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

theorem star_properties :
    (∀ u v, starWeight u v = starWeight v u) ∧ (∀ u, starWeight u u = 0) ∧
    (∀ u v, starWeight u v = 0 ∨ starWeight u v = 1) := by
  unfold starWeight
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    split_ifs <;> grind
  · intro u
    simp
  · intro u v
    split <;> simp

theorem star_minimum (S A : Finset (Fin 10)) (center : 0 ∈ S) (ha : ProperSide S A) :
    1 ≤ cutWeight starWeight S A := by
  have edge : ∃ x ∈ A, ∃ y ∈ S \ A, starWeight x y = 1 := by
    by_cases h : 0 ∈ A
    · obtain ⟨y,hy⟩ := sdiff_nonempty.mpr ha.2.2
      have hy' : y ≠ 0 := fun h0 => (mem_sdiff.mp hy).2 (h0.symm ▸ h)
      exact ⟨0, h, y, hy, by simp [starWeight, hy']⟩
    · obtain ⟨x, hx⟩ := ha.1
      have hx' : x ≠ 0 := fun h0 => h (h0 ▸ hx)
      exact ⟨x, hx, 0, mem_sdiff.mpr ⟨center, h⟩, by simp [starWeight, hx']⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := edge
  have hnn (u v : Fin 10) : 0 ≤ starWeight u v := by
    unfold starWeight
    split <;> norm_num
  rw [← hxy, cutWeight]
  refine le_trans (single_le_sum (f := starWeight x) (fun v _ => hnn x v) hy) ?_
  exact single_le_sum (fun u _ => sum_nonneg (fun v _ => hnn u v)) hx

theorem star_leaf_run (i : Fin 10) (hi : i ≠ 0) :
    RefinesByMinCut starWeight decimalThreshold univ {{i}, univ \ {i}} := by
  have center : (0 : Fin 10) ∈ univ \ {i} := by simp [Ne.symm hi]
  have weight : cutWeight starWeight univ {i} = 1 := by
    unfold cutWeight
    rw [sum_singleton]
    simp [starWeight, hi, Ne.symm hi]
  have hs : ProperSide univ {i} :=
    ⟨singleton_nonempty i, subset_univ _, (sdiff_nonempty.mp ⟨0,center⟩)⟩
  have t : decimalThreshold (univ : Finset (Fin 10)).card = 1 := by
    have h : 0 < Real.log 10 := Real.log_pos (by norm_num)
    simp [decimalThreshold, div_self h.ne']
  have rest : decimalThreshold ((univ : Finset (Fin 10)) \ {i}).card < 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_singleton, card_univ, Fintype.card_fin]
    norm_num [decimalThreshold]
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [← singleton_union]
  refine .split _ {i} _ _ hs (by rw [weight, t]) ?_ (.stop _ ?_) (.stop _ ?_)
  · intro A ha
    rw [weight]
    exact star_minimum _ _ (mem_univ _) ha
  · intro A ha
    have h := card_lt_card ha.2
    rw [card_singleton] at h
    have := card_pos.mpr ha.1
    omega
  · exact fun A ha => rest.trans_le (star_minimum _ A center ha)

/-- Choosing different leaves in the same star gives distinct legal outputs
under the decimal logarithm threshold. -/
theorem decimal_threshold_tie :
    ∃ P Q : Finset (Finset (Fin 10)), P ≠ Q ∧
      RefinesByMinCut starWeight decimalThreshold univ P ∧
      RefinesByMinCut starWeight decimalThreshold univ Q := by
  refine ⟨_, _, ?_, star_leaf_run 1 (by decide), star_leaf_run 2 (by decide)⟩
  intro h
  have h1 : ({1} : Finset (Fin 10)) ∈ ({{2}, univ \ {2}} : Finset (Finset (Fin 10))) := by
    rw [← h]
    simp
  rcases mem_insert.mp h1 with he | he
  · exact (by decide : ({1} : Finset (Fin 10)) ≠ {2}) he
  · have he' := congrArg Finset.card (mem_singleton.mp he)
    rw [card_sdiff_of_subset (subset_univ _), card_singleton, card_singleton, card_univ,
      Fintype.card_fin] at he'
    omega

end ClusterCuts
