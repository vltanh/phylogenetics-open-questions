module
public import IndelRounding.Threshold

public section

namespace IndelRounding

theorem weighted_cover_step {S D : Type*} (choices : Finset S) (remaining : Finset D)
    (hne : remaining.Nonempty) (covers : S → D → Bool) (price weight : S → ℝ)
    (hp : ∀ s ∈ choices, 0 ≤ price s) (hw : ∀ s ∈ choices, 0 ≤ weight s)
    (hcover : ∀ d ∈ remaining, 1 ≤ ∑ s ∈ choices.filter (fun s => covers s d = true), weight s) :
    ∃ s ∈ choices, 0 < (remaining.filter (fun d => covers s d = true)).card ∧
      price s / ((remaining.filter (fun d => covers s d = true)).card : ℝ) ≤
        (∑ s ∈ choices, price s * weight s) / (remaining.card : ℝ) := by
  let count (s : S) : ℝ := (remaining.filter (fun d => covers s d = true)).card
  let active := choices.filter (fun s => 0 < (remaining.filter (fun d => covers s d = true)).card)
  have ne : (0 : ℝ) < remaining.card := by exact_mod_cast hne.card_pos
  have coverage : (remaining.card : ℝ) ≤ ∑ s ∈ choices, weight s * count s := by
    calc
      _ = ∑ _ ∈ remaining, (1 : ℝ) := by simp
      _ ≤ ∑ d ∈ remaining, ∑ s ∈ choices, if covers s d = true then weight s else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        rw [← Finset.sum_filter]
        exact hcover d hd
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        simp only [count, ← Finset.sum_boole (fun d => covers s d = true) remaining, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        split <;> simp_all
  have nonempty : active.Nonempty := by
    by_contra h
    have hz : ∑ s ∈ choices, weight s * count s = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hn : ¬0 < (remaining.filter (fun d => covers s d = true)).card :=
        fun hc => h ⟨s, Finset.mem_filter.mpr ⟨hs,hc⟩⟩
      have hzero : (remaining.filter (fun d => covers s d = true)).card = 0 := by omega
      simp [count, hzero]
    linarith
  obtain ⟨s, hs, best⟩ := Finset.exists_min_image active (fun s => price s / count s) nonempty
  obtain ⟨hs', hspos⟩ := Finset.mem_filter.mp hs
  let rate := price s / count s
  have hrate : 0 ≤ rate := div_nonneg (hp s hs') (by change (0 : ℝ) ≤ ((remaining.filter (fun d => covers s d = true)).card : ℝ); positivity)
  have hpay : ∑ x ∈ choices, rate * (weight x * count x) ≤ ∑ x ∈ choices, price x * weight x := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases hx' : 0 < (remaining.filter (fun d => covers x d = true)).card
    · have hpos : 0 < count x := by
        change (0 : ℝ) < ((remaining.filter (fun d => covers x d = true)).card : ℝ)
        exact_mod_cast hx'
      have hl := (le_div_iff₀ hpos).mp (best x (Finset.mem_filter.mpr ⟨hx,hx'⟩))
      calc
        _ = (rate * count x) * weight x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (hw x hx)
    · have hz : (remaining.filter (fun d => covers x d = true)).card = 0 := by omega
      simp only [count, hz, Nat.cast_zero, mul_zero]
      exact mul_nonneg (hp x hx) (hw x hx)
  refine ⟨s, hs', hspos, (le_div_iff₀ ne).mpr ?_⟩
  calc
    rate * (remaining.card : ℝ) ≤ rate * ∑ x ∈ choices, weight x * count x :=
      mul_le_mul_of_nonneg_left coverage hrate
    _ ≤ _ := by rwa [Finset.mul_sum]

end IndelRounding
