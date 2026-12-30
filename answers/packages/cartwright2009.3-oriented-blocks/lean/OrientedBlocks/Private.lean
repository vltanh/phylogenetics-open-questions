module

public import OrientedBlocks.Contrast
public import OrientedBlocks.Identify

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} [Fintype σ] {e f : Emissions σ} {b c : Parameters} {m : ℕ}

theorem insert_prob (hb : valid b) (he : validEmissions e) (i : Fin 2) :
    HasSum (insertWeight b e i) 1 := by
  simpa [insertPgf,pgf_one hb.2.2.1] using insert_sum hb he i (z := 1) (by simp)

theorem normalize_rates (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hf : validEmissions f) (i : Fin 2)
    (a d : ℝ) (ha : a ≠ 0)
    (h : ∀ u, a*insertWeight b e i u = d*insertWeight c f i u) :
    insertWeight b e i = insertWeight c f i := by
  have hi := (insert_prob hb he i).mul_left a
  have hj := (insert_prob hc hf i).mul_left d
  rw [mul_one] at hi hj
  have had := (hj.congr_fun h).unique hi
  subst d
  exact funext fun u => mul_left_cancel₀ ha (h u)

/-- `lem:private` Normalization recovers both insertion probabilities and the length law. -/
theorem identify_inserts (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hf : validEmissions f)
    (hi : informative e) (hπ : e.letter = f.letter) (h : cycleWeight b e = cycleWeight c f)
    (hm : minSupport b.deletion m) (hm' : ∀ k < m, c.deletion k = 0) :
    b.u = c.u ∧ b.insertion = c.insertion := by
  obtain ⟨a,d,ha,hp⟩ := private_proportion hb hc he hi hπ h hm hm'
  have eq (i : Fin 2) : insertWeight b e i = insertWeight c f i := by
    fin_cases i
    · refine normalize_rates hb hc he hf _ (a*(1-b.u 1)) (d*(1-c.u 1))
        (mul_ne_zero ha (sub_pos.mpr (hb.1 1).2.2.2).ne') (fun u => ?_)
      have hu := hp u [] (.inr rfl)
      rw [privatePair,privatePair,show insertWeight b e 1 [] = 1-b.u 1 by rfl,
        show insertWeight c f 1 [] = 1-c.u 1 by rfl] at hu
      simpa [mul_comm,mul_assoc,mul_left_comm] using hu
    · refine normalize_rates hb hc he hf _ (a*(1-b.u 0)) (d*(1-c.u 0))
        (mul_ne_zero ha (sub_pos.mpr (hb.1 0).2.2.2).ne') (fun u => ?_)
      have hu := hp [] u (.inl rfl)
      rw [privatePair,privatePair,show insertWeight b e 0 [] = 1-b.u 0 by rfl,
        show insertWeight c f 0 [] = 1-c.u 0 by rfl] at hu
      simpa [mul_assoc] using hu
  have hu : b.u = c.u := by
    funext i
    exact sub_right_injective (show 1-b.u i = 1-c.u i from congrFun (eq i) [])
  refine ⟨hu,?_⟩
  obtain ⟨x,_,_⟩ := hi
  funext n
  by_cases hn : n = 0
  · rw [hn,hb.2.2.2,hc.2.2.2]
  have hw : wordWeight e = wordWeight f := by unfold wordWeight;rw [hπ]
  have hs := congrFun (eq 0) (List.replicate n x)
  simp only [insertWeight,List.length_replicate,hn,ite_false,←hu,←hw] at hs
  exact mul_left_cancel₀ (hb.1 0).2.2.1.ne'
    (mul_right_cancel₀ (word_positive he _).ne' hs)

theorem identify_length_laws (hb : valid b) (hc : valid c) (h : sameKernel b c)
    (hu : b.u = c.u) (hi : b.insertion = c.insertion) : b = c := by
  have hp : b.p = c.p := by
    funext i
    have h₀ := constant_margin hb hc h i
    rw [←hu] at h₀
    exact sub_right_injective (mul_right_cancel₀ (sub_pos.mpr (hb.1 i).2.2.2).ne' h₀)
  refine same_parameters hp hu (pgf_unique _ _ hb.2.1.1 hc.2.1.1 ?_) hi
  intro z hz
  have hz' := Set.Ioo_subset_Icc_self hz
  have h₀ := margin_eq hb hc h 0 hz'
  simp only [margin,insertPgf,←hp,←hu,←hi] at h₀
  exact mul_left_cancel₀ (hb.1 0).1.ne' (add_left_cancel
    (mul_right_cancel₀ (insert_range hb 0 hz').1.ne' h₀))
end OrientedBlocks
