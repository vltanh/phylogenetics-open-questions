module

public import CriticalCensus.Damping
public import CriticalCensus.LocalTaylor

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def controlled {d : ℕ} (L : Frame d) (s : ℝ) (Q : Fin (d+1) → Block d)
    (c A : ℝ) : Prop :=
  ∀ i t, inDomain s t → ‖phi L s (Q i) t‖ ≤ Real.exp (-(c * ‖t‖^2)) ∧
    c * ‖t‖^2 ≤ rateForm L s (Q i) t ∧ rateForm L s (Q i) t ≤ A * ‖t‖^2 ∧
    ‖phi L s (Q i) t - (Real.exp (-rateForm L s (Q i) t) : ℂ)‖ ≤ A * ‖t‖^3

theorem uniform_control {d : ℕ} {S : Set (Fin d → ℤ)} {L : Frame d} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hl : latticeFrame S L) (hz : 0 ∈ S)
    {Q : Fin (d+1) → Block d} (hQ : ∀ i, ∀ v ∈ S, ∃ y ∈ (Q i).support, v = projected y) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ controlled L s Q c A := by
  choose c hc hdecay using fun i => phi_decay hd hs hl hz (hQ i)
  choose a ha hrate using fun i => rate_bounds L s (Q i)
  choose r hr hcmp using fun i => phi_comparison L hs (Q i)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => a k + r k) Finset.univ_nonempty
  refine ⟨c i, a j + r j, hc i, add_pos (ha j) (hr j), ?_⟩
  intro k t ht
  have hck := mul_le_mul_of_nonneg_right (hi k (Finset.mem_univ _)) (sq_nonneg ‖t‖)
  have hup : a k + r k ≤ a j + r j := hj k (Finset.mem_univ _)
  obtain ⟨hp,hq⟩ := hdecay k t ht
  exact ⟨hp.trans (Real.exp_le_exp.mpr (neg_le_neg hck)), hck.trans hq,
    (hrate k t).2.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (hr k).le).trans hup) (sq_nonneg _)),
    (hcmp k t ht).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (ha k).le).trans hup) (by positivity))⟩

end CriticalCensus
