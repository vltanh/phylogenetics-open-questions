module

public import NNISPRGap.Signals

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 4** (`lem:counts`). Split probabilities and exceptional probability under the equal site mixture. -/
theorem mixture_centered {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (ht : 100000*(n:ℝ)*q.H^2 ≤ q.s)
    (S U : Component E D) (hw : ∀ i, D.w i = (intensity S i + intensity U i)/2) :
    centered D q (mixture S U q.s) := by
  obtain ⟨h₁,h₁'⟩ := component_signals q hm S
  obtain ⟨h₂,h₂'⟩ := component_signals q hm U
  obtain ⟨hn, _⟩ := scale_bounds q
  have ht' : 100000*q.H^2 ≤ q.s := by
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg q.H)]
  obtain ⟨ha,ha'⟩ := site_law (edge_errors q hm S).1 S.f
  obtain ⟨hb,hb'⟩ := site_law (edge_errors q hm U).1 U.f
  have hprob (A : X → Prop) : chance (mixture S U q.s) A =
      (chance (site S.f (edgeLaw S q.s)) A + chance (site U.f (edgeLaw U q.s)) A)/2 := by
    unfold chance mixture
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  refine ⟨⟨fun x => div_nonneg (add_nonneg (ha x) (hb x)) (by norm_num), ?_⟩, ?_, ?_⟩
  · unfold mixture
    rw [← Finset.sum_div, Finset.sum_add_distrib, ha', hb']
    norm_num
  · intro i
    rw [hprob, hw i]
    obtain ⟨h₃,h₄⟩ := abs_le.mp (h₁ i)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (h₂ i)
    apply abs_le.mpr
    constructor <;> linarith [sq_nonneg q.H]
  · rw [hprob, le_div_iff₀ (show 0 < 20000*(n:ℝ) by linarith)]
    have hsum := add_le_add h₁' h₂'
    nlinarith [mul_le_mul_of_nonneg_right hsum (by linarith : (0:ℝ) ≤ n),
      mul_nonneg (by linarith : (0:ℝ) ≤ n) (sq_nonneg q.H)]


end NNISPRGap
