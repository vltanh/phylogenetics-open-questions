module

public import LogDetAnomalies.Paths

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem path_estimate {E : Type*} [DecidableEq E] (a b : E → ℝ) (e : E)
    (s O R u l : ℝ) (hs : 0 < s) (hu : 0 < u) (hlow : 0 < l)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V : Finset E) (L : List E)
    (hl : chronological a b R t L) (hn : L.Nodup) :
    let ref := if e ∈ L ∧ e ∈ V then stage s u (a e) (b e) O else O
    ref ≤ pathValue a b (boost e u l) s O V L ∧
      pathValue a b (boost e u l) s O V L ≤ ref + l*(R-t) := by
  have hk (x) : 0 < boost e u l x := by unfold boost; split <;> assumption
  induction L generalizing t with
  | nil =>
    have : t ≤ R := hl
    simp [pathValue, mul_nonneg hlow.le (sub_nonneg.mpr this)]
  | cons x xs ih =>
    obtain ⟨ha,hab,h⟩ := hl
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hn
    have ht' := (ht.trans ha).trans hab.le
    have htime : t ≤ b x := ha.trans hab.le
    have hcost := mul_le_mul_of_nonneg_left (sub_le_sub_left htime R) hlow.le
    have hr := finish_time h
    have bounds := ih _ ht' h hnd
    obtain ⟨lo,hi⟩ := path_bounds a b (boost e u l) s O R hs hk hO hR _ ht' V xs h
    have hp := stage_bounds hs (hk x) (ht.trans ha) hab (hO.le.trans lo) hi
    simp only [pathValue, List.mem_cons]
    by_cases hv : x ∈ V
    · simp only [hv, ↓reduceIte]
      by_cases xe : x = e
      · subst x
        simp only [hx, false_and, hv, true_or, true_and, ↓reduceIte] at bounds ⊢
        have hvv := survival_bounds hu hab
        have hls := mul_le_mul_of_nonneg_left lo hvv.1.le
        have hdiff := mul_le_mul_of_nonneg_left (sub_le_sub_right bounds.2 O) hvv.1.le
        have hcap := mul_le_mul_of_nonneg_right hvv.2.1.le
          (mul_nonneg hlow.le (sub_nonneg.mpr hr))
        have hku : boost e u l e = u := by simp [boost]
        rw [hku]
        unfold stage
        constructor <;> linarith
      · have hkl : boost e u l x = l := by simp [boost,xe]
        rw [hkl] at hp ⊢
        simp only [Ne.symm xe, false_or]
        refine ⟨bounds.1.trans hp.1.le, ?_⟩
        linarith [hp.2.2, bounds.2,mul_le_mul_of_nonneg_left ha hlow.le]
    · simp only [hv, ↓reduceIte]
      have eq : ((e = x ∨ e ∈ xs) ∧ e ∈ V) ↔ e ∈ xs ∧ e ∈ V := by
        constructor
        · rintro ⟨rfl|he,hm⟩
          · contradiction
          · exact ⟨he,hm⟩
        · rintro ⟨he,hm⟩
          exact ⟨Or.inr he,hm⟩
      simp only [eq]
      exact ⟨bounds.1,bounds.2.trans (add_le_add le_rfl hcost)⟩

end LogDetAnomalies
