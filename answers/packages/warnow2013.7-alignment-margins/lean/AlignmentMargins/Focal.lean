module
public import AlignmentMargins.Edit

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

namespace Block
variable {n q : ℕ} {ν : ℝ} {M T : Model (n+1)}

structure Plan (q : ℕ) (M T : Model (n+1)) (ν : ℝ) where
  w : (Fin n → Bool) → ℝ
  pos : ∀ σ, 0 ≤ w σ
  total : ∑ σ, w σ = 1
  mean : ∀ i : Fin n, corr M 0 i.succ + ν/2 * (∑ σ, w σ * blockChange q (σ i)) =
      corr T 0 i.succ * (1-ν/2)
  same : ∀ i j : Fin n, i.succ ≠ j.succ → corr M i.succ j.succ = corr T i.succ j.succ

lemma build_plan (hq : 2 ≤ q) (hν : 0 < ν) (hν' : ν < 1)
    (hm : ∀ i : Fin n, 0 < corr M 0 i.succ ∧ corr M 0 i.succ ≤ ν/(4*q:ℝ))
    (ht : ∀ i : Fin n, 0 < corr T 0 i.succ ∧ corr T 0 i.succ ≤ ν/(4*q:ℝ))
    (hs : ∀ i j : Fin n, i.succ ≠ j.succ → corr M i.succ j.succ = corr T i.succ j.succ) :
    Nonempty (Plan q M T ν) := by
  let target := fun i : Fin n => (corr T 0 i.succ * (1-ν/2) - corr M 0 i.succ) / (ν/2)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hb : ∀ i, -1 ≤ target i ∧ target i ≤ 1/(q-1:ℝ) := by
    intro i
    unfold target
    obtain ⟨hm1,hm2⟩ := hm i
    obtain ⟨ht1,ht2⟩ := ht i
    have hpos : 0 < ν/2 := by positivity
    have hlow : ν/(4*q:ℝ) ≤ ν/2 :=
      div_le_div_of_nonneg_left hν.le (by norm_num) (by linarith)
    have hhigh : ν/(4*q:ℝ) ≤ 1/(q-1:ℝ) * (ν/2) := by
      have hp : (0:ℝ) < q-1 := by linarith
      field_simp
      nlinarith
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> nlinarith
  obtain ⟨w,hw,h1,he⟩ := box_mixture q n hq target hb
  refine ⟨w,hw,h1,?_,hs⟩
  intro i
  rw [he]
  unfold target
  rw [mul_div_cancel₀ _ (by positivity : ν/2 ≠ 0)]
  ring

lemma original_mean {stream : ℕ → Fin (n+1) → Fin q} (hr : regular M stream)
    (i j : Fin (n+1)) :
    Tendsto (fun m : ℕ => (∑ k, score (toRows stream (2*m) i k) (toRows stream (2*m) j k)) /
      (2*m : ℕ)) atTop (nhds (corr M i j)) := by
  have h := hr.1 i j
  simp_rw [Finset.sum_range] at h
  exact h

lemma focal_limit (hq : 2 ≤ q) (hν : 0 < ν) (hν' : ν < 1)
    (p : Plan q M T ν) {stream : ℕ → Fin (n+1) → Fin q}
    (hr : regular M stream) {A B : Fin q} (hAB : A ≠ B)
    (hp : ∀ x y : Fin (n+1) → Fin q, ν < siteMass M x * siteMass M y)
    (i : Fin n) :
    Tendsto (fun m : ℕ => pairedScore (toRows stream (2*m))
      (align A B p.w ν m (toRows stream (2*m))) 0 i.succ) atTop (nhds (corr T 0 i.succ)) := by
  have ho := original_mean hr 0 i.succ
  have hv := quota_score p.pos p.total hν.le (fun σ => blockChange q (σ i))
  have hl := (round_limit hν.le).div_const 2
  have h := (ho.add hv).div (tendsto_const_nhds.sub hl) (by linarith : 1-ν/2 ≠ 0)
  rw [p.mean, mul_div_cancel_right₀ _ (by linarith : 1-ν/2 ≠ 0)] at h
  apply h.congr'
  filter_upwards [enough (A := A) (B := B) hr hν.le hp p.pos p.total,
    eventually_gt_atTop 0] with m hm hpos
  unfold align
  rw [selected_score hq hAB hm,quota_sum p.pos p.total hν.le]
  have hm' : (0:ℝ) < m := by positivity
  simp only [Pi.div_apply]
  rw [← add_div]
  push_cast
  rw [div_div, mul_sub, mul_one]
  have he : (2:ℝ) * m * ((⌊(m:ℝ)*ν⌋₊ : ℝ)/m/2) = (⌊(m:ℝ)*ν⌋₊ : ℝ) := by field_simp
  rw [he]

lemma all_limits (hq : 2 ≤ q) (hν : 0 < ν) (hν' : ν < 1)
    (p : Plan q M T ν) {stream : ℕ → Fin (n+1) → Fin q}
    (hr : regular M stream) {A B : Fin q} (hAB : A ≠ B)
    (hp : ∀ x y : Fin (n+1) → Fin q, ν < siteMass M x * siteMass M y)
    (i j : Fin (n+1)) (hij : i ≠ j) :
    Tendsto (fun m : ℕ => pairedScore (toRows stream (2*m))
      (align A B p.w ν m (toRows stream (2*m))) i j) atTop (nhds (corr T i j)) := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · exact focal_limit hq hν hν' p hr hAB hp _
  · rw [model_corr_symm _ _ 0]
    simp_rw [align,reversed_score]
    exact focal_limit hq hν hν' p hr hAB hp _
  simp_rw [align,unshifted_score _ _ _ _ hij,← p.same _ _ hij]
  exact original_mean hr _ _

end Block
end AlignmentMarginsProof
