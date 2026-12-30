module

public import Discordance.ClockComparison

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {S T I : Type*} [Fintype S] [Fintype T] [Fintype I]

lemma clock_mono {A : S → S → ℝ} {p : S → ℝ} (ha : ∀ i j, 0 ≤ A i j) (hp : probLaw p)
    {f g : S → ℝ} (h : ∀ i, f i ≤ g i) {s : ℝ} (hs : 0 < s) :
    clockCurve A p f s ≤ clockCurve A p g s := by
  have hm : ∀ i, clockValue A s f i ≤ clockValue A s g i := by
    have hmin := clock_minimum ha hs (clockValue A s g - clockValue A s f)
      (by
        rw [map_sub, (clock_equation A ha _ hs _ _).mpr rfl,
          (clock_equation A ha _ hs _ _).mpr rfl]
        exact fun i => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h i) hs.le))
    exact fun i => sub_nonneg.mp (hmin i)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hp.1 i)

lemma clock_nonneg {A : S → S → ℝ} {p : S → ℝ} (ha : ∀ i j, 0 ≤ A i j) (hp : probLaw p)
    {f : S → ℝ} (h : ∀ i, 0 ≤ f i) {s : ℝ} (hs : 0 < s) : 0 ≤ clockCurve A p f s := by
  have hzero : (0 : S → ℝ) = clockValue A s 0 :=
    (clock_equation A ha _ hs _ _).mp (by simp)
  have hn := clock_mono ha hp (f := 0) (g := f) h hs
  simpa only [clockCurve, ← hzero, map_zero] using hn

/-- `thm:clockposterior` Normalizing a marked clock curve gives a conditional event probability. -/
theorem clock_conditional (A : S → S → ℝ) (ha : ∀ i j, 0 ≤ A i j) (p : S → ℝ)
    (hp : probLaw p) (f g : S → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ f i)
    (s : ℝ) (hs : 0 < s) (hd : 0 < clockCurve A p f s) :
    clockCurve A p g s / clockCurve A p f s ∈ Set.Icc (0 : ℝ) 1 ∧
    clockCurve A p g s / clockCurve A p f s * clockCurve A p f s = clockCurve A p g s := by
  have hm := clock_mono ha hp (fun i => (hg i).2) hs
  exact ⟨⟨div_nonneg (clock_nonneg ha hp (fun i => (hg i).1) hs) hd.le,
    (div_le_iff₀ hd).mpr (by simpa using hm)⟩, div_mul_cancel₀ _ hd.ne'⟩

lemma clock_disintegrate {A : S → S → ℝ} {p : S → ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hp : probLaw p) {f g : S → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ f i)
    {s : ℝ} (hs : 0 < s) :
    clockCurve A p g s / clockCurve A p f s * clockCurve A p f s = clockCurve A p g s := by
  by_cases hd : 0 < clockCurve A p f s
  · exact (clock_conditional A ha p hp f g hg s hs hd).2
  have hn := clock_nonneg ha hp (fun i => (hg i).1) hs
  have hu := clock_mono ha hp (fun i => (hg i).2) hs
  rw [le_antisymm (not_lt.mp hd) (hn.trans hu), mul_zero]
  exact le_antisymm hn (hu.trans (not_lt.mp hd))

/-- `thm:clockposterior` The same panel decides agreement of all defined conditional probabilities. -/
theorem clock_posterior (A : S → S → ℝ) (B : T → T → ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (p f g : S → ℝ) (q f' g' : T → ℝ) (hp : probLaw p) (hq : probLaw q)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ f i) (hg' : ∀ i, 0 ≤ g' i ∧ g' i ≤ f' i)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hcard : Fintype.card S + Fintype.card T ≤ Fintype.card I + 1)
    (hm : ∀ i, clockCurve A p f (s i) = clockCurve B q f' (s i)) :
    (∀ i, clockCurve A p g (s i) = clockCurve B q g' (s i)) ↔
    ∀ t, 0 < t → 0 < clockCurve A p f t →
      clockCurve A p g t / clockCurve A p f t = clockCurve B q g' t / clockCurve B q f' t := by
  have he := (clock_cutoff A B ha hb _ _ _ _ hp hq s hs hi hcard).mp hm
  rw [clock_cutoff A B ha hb _ _ _ _ hp hq s hs hi hcard]
  constructor
  · intro h t ht _
    rw [h t ht, he t ht]
  · intro h t ht
    rw [← clock_disintegrate ha hp hg ht, ← clock_disintegrate hb hq hg' ht,
      ← he t ht]
    have hn := clock_nonneg ha hp (fun i => (hg i).1.trans (hg i).2) ht
    rcases hn.eq_or_lt with hz | hd
    · rw [← hz, mul_zero, mul_zero]
    rw [h t ht hd, he t ht]

end Discordance.Proof
