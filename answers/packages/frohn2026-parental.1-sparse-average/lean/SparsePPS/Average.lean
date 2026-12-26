module

public import SparsePPS.Defs

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace FiniteLaw

variable (P : FiniteLaw)

lemma mono {f g : ℕ → ℚ} (h : ∀ i ∈ P.support, f i ≤ g i) : mean P f ≤ mean P g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (P.nonneg i hi)

lemma add (f g : ℕ → ℚ) : mean P (fun i => f i + g i) = mean P f + mean P g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma const (x : ℚ) : mean P (fun _ => x) = x := by
  unfold mean
  rw [← sum_mul, P.total, one_mul]

lemma scale (x : ℚ) (f : ℕ → ℚ) : mean P (fun i => x * f i) = x * mean P f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma div (x : ℚ) (f : ℕ → ℚ) : mean P (fun i => f i / x) = mean P f / x := by
  simp only [mean, mul_div_assoc, sum_div]

lemma maxima {f : ℕ → ℚ} {x : ℚ} (h : ∀ i ∈ P.support, f i ≤ x) : mean P f ≤ x :=
  (P.mono (g := fun _ => x) h).trans_eq (P.const x)

lemma transfer (good : ℕ → Bool) (i e : ℕ → ℚ) (cap : ℚ) (hc : 0 ≤ cap)
    (scores : ∀ k ∈ P.support, (i k = 0 ∨ 1 ≤ i k) ∧ e k ≤ i k ∧ e k ≤ cap)
    (n bad : ℚ) (hb : mean P (fun k => if good k then 0 else 1) ≤ bad)
    (hz : mean P (fun k => if good k then (max 1 (i k))⁻¹ else 0) ≤ 16 / n) :
    mean P (fun k => relative (e k) (i k)) ≤ 16 * cap / n + bad := by
  let recip := fun k => if good k then (max 1 (i k))⁻¹ else 0
  let fail := fun k => if good k then (0 : ℚ) else 1
  have hle : mean P (fun k => relative (e k) (i k)) ≤ mean P (fun k => cap * recip k + fail k) := by
    refine P.mono fun k hk => ?_
    obtain ⟨hi, he, hcap⟩ := scores k hk
    unfold relative recip fail
    rcases hi with hi|hi
    · simp only [hi, ite_true]
      split <;> norm_num
      linarith
    have hpos : 0 < i k := by linarith
    rw [ite_eq_right hpos.ne', max_eq_right hi]
    split
    · rw [add_zero, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hcap hpos.le
    rw [mul_zero, zero_add]
    exact (div_le_one hpos).mpr he
  rw [P.add, P.scale] at hle
  exact hle.trans (add_le_add ((mul_le_mul_of_nonneg_left hz hc).trans_eq (by ring)) hb)

end FiniteLaw

theorem average_transfer (prior : FiniteLaw) (draw : ℕ → FiniteLaw)
    (height : ℕ → ℚ) (good : ℕ → ℕ → Bool) (i l a : ℕ → ℕ → ℚ)
    (n r : ℚ) (hn : 0 < n) (hr : 0 ≤ r) (hh : ∀ t ∈ prior.support, 0 ≤ height t)
    (hBad : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then 0 else 1) ≤ 80 * r * height t / n)
    (hRec : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then (max 1 (i t k))⁻¹ else 0) ≤ 16 / n)
    (hScore : ∀ t ∈ prior.support, ∀ k ∈ (draw t).support,
      (i t k = 0 ∨ 1 ≤ i t k) ∧ 0 ≤ l t k ∧ l t k ≤ i t k ∧
      i t k ≤ a t k ∧ a t k ≤ 2 * i t k ∧ i t k - l t k ≤ r ∧
      a t k - i t k ≤ r * (8 * height t + 28)) :
    mean prior (fun t => mean (draw t) (fun k => relative (i t k - l t k) (i t k))) ≤
      (16 * r + 80 * r * mean prior height) / n ∧
    mean prior (fun t => mean (draw t) (fun k => relative (a t k - i t k) (i t k))) ≤
      (16 * r * (8 * mean prior height + 28) + 80 * r * mean prior height) / n := by
  constructor
  · have hle := prior.mono (f := fun t =>
      mean (draw t) (fun k => relative (i t k - l t k) (i t k)))
      (g := fun t => 16*r/n + 80*r*height t/n) (by
        intro t ht
        refine (draw t).transfer (good t) (i t) (fun k => i t k - l t k) r hr ?_
          n _ (hBad t ht) (hRec t ht)
        intro k hk
        obtain ⟨hi, hl, _, _, _, hd, _⟩ := hScore t ht k hk
        exact ⟨hi, by linarith, hd⟩)
    rw [prior.add, prior.const, prior.div, prior.scale] at hle
    exact hle.trans_eq (by field_simp [hn.ne'])
  have hle := prior.mono (f := fun t =>
    mean (draw t) (fun k => relative (a t k - i t k) (i t k)))
    (g := fun t => 16*(r*(8*height t+28))/n + 80*r*height t/n) (by
      intro t ht
      refine (draw t).transfer (good t) (i t) (fun k => a t k - i t k) (r*(8*height t+28))
        (mul_nonneg hr (by linarith [hh t ht])) ?_ n _ (hBad t ht) (hRec t ht)
      intro k hk
      obtain ⟨hi, _, _, _, ha, _, hd⟩ := hScore t ht k hk
      exact ⟨hi, by linarith, hd⟩)
  rw [prior.add, prior.div, prior.scale, prior.scale, prior.add, prior.scale, prior.const,
      prior.div, prior.scale] at hle
  exact hle.trans_eq (by ring)

end SparsePPS
