module

public import Discordance.Defs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof


variable {T : Type*} [Fintype T]

lemma coordinate_le_one {p : T → ℝ} (hp : probLaw p) (i : T) : p i ≤ 1 :=
  (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans hp.2.le

lemma normalize_mass (f p : T → ℝ) (hf : ∀ i, 0 ≤ f i) (hp : probLaw p)
    {r : ℝ} (hs : ∑ i, f i = r) : ∃ u, probLaw u ∧ ∀ i, r * u i = f i := by
  have hn : 0 ≤ r := hs ▸ sum_nonneg (fun i _ => hf i)
  rcases hn.eq_or_lt with hz | h
  · refine ⟨p, hp, fun i => ?_⟩
    have hi := single_le_sum (f := f) (fun j _ => hf j) (mem_univ i)
    rw [← hz, zero_mul]
    exact le_antisymm (hf i) (hi.trans (hs.trans hz.symm).le)
  · refine ⟨fun i => f i * r⁻¹, ⟨fun i => mul_nonneg (hf i) (inv_nonneg.mpr hn), ?_⟩, fun i => ?_⟩
    · rw [← sum_mul, hs, mul_inv_cancel₀ h.ne']
    · rw [mul_left_comm, mul_inv_cancel₀ h.ne', mul_one]

lemma coupling_total {x : T → T → ℝ} {q p : T → ℝ}
    (hc : coupling x q p) (hp : probLaw p) : probLaw q := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [← hc.2.1 t]
    exact sum_nonneg (fun y _ => hc.1 t y)
  simp_rw [← hc.2.1]
  rw [sum_comm]
  simp_rw [hc.2.2]
  exact hp.2

lemma row_mismatch [DecidableEq T] (x : T → T → ℝ) (i : T) :
    (∑ j, if i = j then 0 else x i j) = (∑ j, x i j) - x i i := by
  calc
    _ = ∑ j, (x i j - if i = j then x i j else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases h : i = j <;> simp [h]
    _ = _ := by rw [sum_sub_distrib, sum_ite_eq_of_mem _ _ _ (mem_univ i)]

/-- `lem:transport` The excess of the mandatory masses bounds every mismatch probability. -/
theorem coupling_mismatch_lower {T : Type*} [Fintype T] [DecidableEq T]
    (x : T → T → ℝ) (k q p : T → ℝ)
    (hc : coupling x q p) (hk : ∀ t, k t ≤ q t) :
    positiveExcess k p ≤ mismatch x := by
  unfold positiveExcess mismatch
  refine sum_le_sum fun i _ => max_le ?_ ?_
  · apply sum_nonneg
    intro j _
    split
    · exact le_rfl
    · exact hc.1 i j
  · rw [row_mismatch, hc.2.1]
    have hc' : x i i ≤ p i := by
      rw [← hc.2.2 i]
      exact single_le_sum (f := fun j => x j i) (fun j _ => hc.1 j i) (mem_univ i)
    exact sub_le_sub (hk i) hc'

/-- `lem:transport` The surplus can be routed to deficits with exactly the prescribed mismatch. -/
theorem attain_mandatory_mismatch {T : Type*} [Fintype T] [DecidableEq T]
    (k p : T → ℝ) (hp : probLaw p)
    (hk : ∀ t, 0 ≤ k t) (hks : ∑ t, k t ≤ 1) :
    ∃ q : T → ℝ, ∃ x : T → T → ℝ,
      (∀ t, k t ≤ q t) ∧ coupling x q p ∧
      mismatch x = positiveExcess k p := by
  let a := fun i => max 0 (k i - p i)
  let d := fun i => max 0 (p i - k i)
  let m := ∑ i, a i
  let s := ∑ i, d i
  have ha (i) : 0 ≤ a i := le_max_left _ _
  have hd (i) : 0 ≤ d i := le_max_left _ _
  have hm : 0 ≤ m := sum_nonneg fun i _ => ha i
  have hab (i) : a i - d i = k i - p i := by
    dsimp [a, d]
    rcases le_total (k i) (p i) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
  have hms : m ≤ s := by
    apply sub_nonpos.mp
    dsimp [m, s]
    rw [← sum_sub_distrib]
    simp_rw [hab]
    rw [sum_sub_distrib, hp.2]
    exact sub_nonpos.mpr hks
  obtain ⟨u, hu, hsu⟩ := normalize_mass d p hd hp (r := s) rfl
  let g := fun i => p i - m * u i
  have hg (i) : p i - d i ≤ g i :=
    sub_le_sub_left ((mul_le_mul_of_nonneg_right hms (hu.1 i)).trans (hsu i).le) _
  have hg₀ (i) : 0 ≤ g i := (sub_nonneg.mpr
    (max_le (hp.1 i) (sub_le_self _ (hk i)))).trans (hg i)
  have hz (i) : a i * u i = 0 := by
    by_cases h : k i ≤ p i
    · rw [show a i = 0 by exact max_eq_left (sub_nonpos.mpr h), zero_mul]
    · have hp' := lt_of_not_ge h
      have hd₀ : d i = 0 := max_eq_left (sub_nonpos.mpr hp'.le)
      have hs' : 0 < s := (lt_of_lt_of_le ((sub_pos.mpr hp').trans_le (le_max_right _ _))
          (single_le_sum (f := a) (fun j _ => ha j) (mem_univ i))).trans_le hms
      have hu₀ := (mul_eq_zero.mp ((hsu i).trans hd₀)).resolve_left hs'.ne'
      rw [hu₀, mul_zero]
  let x := fun i j => (if i = j then g i else 0) + a i * u j
  have rx (i) : ∑ j, x i j = g i + a i := by
    simp only [x, sum_add_distrib, ← mul_sum, hu.2, mul_one]
    simp
  refine ⟨fun i => g i + a i, x, fun i => ?_, ⟨?_, rx, ?_⟩, ?_⟩
  · linarith [hg i, hab i]
  · intro i j
    refine add_nonneg ?_ (mul_nonneg (ha i) (hu.1 j))
    split
    · exact hg₀ i
    · exact le_rfl
  · intro j
    simp only [x, sum_add_distrib, ← sum_mul]
    rw [sum_ite_eq', ite_eq_left (mem_univ j)]
    exact sub_add_cancel (p j) (m * u j)
  · refine sum_congr rfl fun i _ => ?_
    rw [row_mismatch, rx]
    change _ - ((if i = i then g i else 0) + a i * u i) = a i
    rw [hz i, ite_eq_left rfl]
    ring

end Discordance.Proof
