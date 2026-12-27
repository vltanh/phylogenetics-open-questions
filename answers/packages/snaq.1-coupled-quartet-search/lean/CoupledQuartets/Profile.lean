module

public import CoupledQuartets.Bound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace CoupledQuartets


theorem exclusion_margin {q : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty)
    (hcj : ∀ b ∈ J, isCF b) (outside : p ∉ J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ c : Counts q, rowTotal c n →
      capacity p c ((1+δ) * n) → profile J c < score c p := by
  obtain ⟨x,hx,hmax⟩ := hj.exists_isMaxOn hnj (affinity_continuous p).continuousOn
  have hlt := affinity_lt hp (hcj x hx) (fun e => outside (e ▸ hx))
  have hnn : 0 ≤ affinity p x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let δ := ((q:ℝ) - affinity p x) / (affinity p x + 1)
  have pos : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  have bd : (1+δ) * affinity p x < q := by
    have e : δ * (affinity p x + 1) = (q:ℝ) - affinity p x :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨δ,pos,?_⟩
  intro n hn c ht hc
  apply score_separates p J hp hj hnj hcj c ht _ hc
  intro b hb
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left (hmax hb) (by positivity : (0:ℝ) ≤ 1+δ)).trans_lt bd)
    (by positivity)

theorem profile_inclusion {q : ℕ} (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, isCF p) (hcj : ∀ p ∈ J, isCF p) :
    I ⊆ J ↔ dominates I J := by
  constructor
  · intro h c _
    obtain ⟨p,hp,hp',_⟩ := profile_attained I hi hni c
    obtain ⟨b,_,hb',hbest⟩ := profile_attained J hj hnj c
    rw [← hp',← hb']
    exact hbest p (h hp)
  · intro h p hp
    by_contra outside
    obtain ⟨δ,hδ,away⟩ := exclusion_margin p J (hci p hp) hj hnj hcj outside
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / δ)
    have hn0 : 0 < n := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 2/δ).trans hn)
    obtain ⟨c,ht,hc⟩ := rounded_counts p (hci p hp) n
    have bd : (n:ℝ) + 2 ≤ (1+δ) * n := by linarith [(div_lt_iff₀ hδ).mp hn]
    have gap := away n hn0 c ht (fun k i =>
      (hc k i).trans (mul_le_mul_of_nonneg_right bd ((hci p hp).1 k i)))
    obtain ⟨b,_,eq,hbest⟩ := profile_attained I hi hni c
    exact gap.not_ge ((hbest p hp).trans (eq.le.trans (h c ⟨n,hn0,ht⟩)))

theorem profile_equivalence {q : ℕ} (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, isCF p) (hcj : ∀ p ∈ J, isCF p) :
    I = J ↔ ∀ c : Counts q, equalTotal c → profile I c = profile J c := by
  constructor
  · rintro rfl _ _
    rfl
  · intro h
    exact Set.Subset.antisymm
      ((profile_inclusion I J hi hj hni hnj hci hcj).mpr fun c hc => (h c hc).le)
      ((profile_inclusion J I hj hi hnj hni hcj hci).mpr fun c hc => (h c hc).ge)

open Filter Topology

theorem empirical_selection {q : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty)
    (hcj : ∀ b ∈ J, isCF b) (outside : p ∉ J)
    (c : ℕ → Counts q) (totals : ∀ n, rowTotal (c n) n)
    (support : ∀ n k i, p k i = 0 → c n k i = 0)
    (converges : ∀ k i, Tendsto (fun n : ℕ => (c n k i:ℝ) / n) atTop (𝓝 (p k i))) :
    ∀ᶠ n in atTop, profile J (c n) < score (c n) p := by
  obtain ⟨δ,hδ,away⟩ := exclusion_margin p J hp hj hnj hcj outside
  have large : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have close : ∀ᶠ n : ℕ in atTop, capacity p (c n) ((1+δ)*n) := by
    unfold capacity
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    rcases (hp.1 k i).eq_or_lt with e|h
    · exact Eventually.of_forall fun n => by simp [support n k i e.symm,e.symm]
    have lt : p k i < (1+δ)*p k i := by nlinarith
    refine ((converges k i).eventually (gt_mem_nhds lt) |>.and large).mono ?_
    rintro n ⟨h1,h2⟩
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr h2
    rw [mul_right_comm]
    exact ((div_lt_iff₀ hn).mp h1).le
  exact (large.and close).mono fun n h => away n h.1 (c n) (totals n) h.2

end CoupledQuartets
