module

public import ThresholdCutoff.Widths

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


variable {δ depth q : ℚ}

theorem short_reverse (h : goodShort d D q δ) : goodShort D d q δ := by
  intro x y hxy he
  rw [abs_sub_comm]
  exact h _ _ hxy (by rwa [min_comm])

theorem edge_push (h : goodShort d D (depth+δ) δ) (hq : q ≤ depth+δ)
    (x y : X) (he : thresholdEdge d q x y) : thresholdEdge D (q+δ) x y := by
  have hl := h x y he.1 ((min_le_left _ _).trans (he.2.trans hq))
  exact ⟨he.1,by linarith [(abs_le.mp hl).1, he.2]⟩

theorem noisy_equiv (hδ : 0 ≤ δ) (hm : Margin D δ) (hg : goodShort d D (depth+δ) δ)
    (hq : q ≤ depth + δ) (he : Distinct a b c e) (hw : width d a b c e ≤ q) :
    fourPoint d ⟨a,b,c,e⟩ ↔ Display D a b c e := by
  have h (x y) (hn : x ≠ y) (hle : d x y ≤ q) :=
    hg _ _ hn ((min_le_left _ _).trans (hle.trans hq))
  obtain ⟨hab,hac,hae,hbc,hbe,hce⟩ := width_le.mp hw
  have h₁ := h a b he.1 hab
  have h₂ := h a c he.2.1 hac
  have h₃ := h a e he.2.2.1 hae
  have h₄ := h b c he.2.2.2.1 hbc
  have h₅ := h b e he.2.2.2.2.1 hbe
  have h₆ := h c e he.2.2.2.2.2 hce
  rcases hm a b c e he with ha|ha|ha
  · have hs := four_point_stability _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨h₁,h₆,h₂,h₅,h₃,h₄⟩ ha
    exact iff_of_true ⟨(lt_min_iff.mp hs).1.le,(lt_min_iff.mp hs).2.le⟩
      ⟨he,by linarith⟩
  · have hs := four_point_stability _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨h₂,h₅,h₁,h₆,h₃,h₄⟩ ha
    refine iff_of_false (fun h => (not_le.mpr (lt_min_iff.mp hs).1) h.1) ?_
    intro hd
    linarith [(lt_min_iff.mp ha).1,(lt_min_iff.mp hd.2).1]
  · have hs := four_point_stability _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨h₃,h₄,h₁,h₆,h₂,h₅⟩ ha
    refine iff_of_false (fun h => (not_le.mpr (lt_min_iff.mp hs).1) h.2) ?_
    intro hd
    linarith [(lt_min_iff.mp ha).1,(lt_min_iff.mp hd.2).2]

theorem input_sound (hδ : 0 ≤ δ) (hm : Margin D δ) (hg : goodShort d D (depth+δ) δ)
    (hq : q ≤ depth + δ) : Sound D (Input d q) := by
  intro a b c e he
  exact (noisy_equiv hδ hm hg hq he.1 he.2.1).mp he.2.2

theorem true_input (hδ : 0 ≤ δ) (hm : Margin D δ) (hg : goodShort d D (depth+δ) δ)
    (h : Display D a b c e ∧ width D a b c e ≤ depth) : Input d (depth + δ) a b c e := by
  have hw := width_push h.1.1 h.2 (edge_push (short_reverse hg) (by linarith))
  exact ⟨h.1.1,hw,(noisy_equiv hδ hm hg le_rfl h.1.1 hw).mpr h.1⟩

end ThresholdCutoffProof
