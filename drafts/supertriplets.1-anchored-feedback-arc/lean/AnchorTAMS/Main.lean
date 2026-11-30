import AnchorTAMS.Defs

namespace AnchorTAMS
variable {n : ℕ}

private theorem key_lt {d tie : Fin n → ℕ} (ht : ∀ x, tie x ≤ n)
    {x y : Fin n} (h : d x < d y) : key d tie x < key d tie y := by
  have hstep : d x + 1 ≤ d y := by omega
  have hm := Nat.mul_le_mul_right (n + 1) hstep
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hx := ht x
  unfold key
  omega

private theorem key_injective {d tie : Fin n → ℕ}
    (ht : ∀ x, tie x ≤ n) (hi : Function.Injective tie) :
    Function.Injective (key d tie) := by
  intro x y hxy
  rcases lt_trichotomy (d x) (d y) with h | h | h
  · exact False.elim ((ne_of_lt (key_lt ht h)) hxy)
  · apply hi
    unfold key at hxy
    rw [h] at hxy
    omega
  · exact False.elim ((ne_of_lt (key_lt ht h)) hxy.symm)

private theorem two_ties {n : ℕ} {ι : Type*} [Fintype ι]
    (s t : ι → Fin n) (w : ι → ℕ) (d : Fin n → ℕ) (c : ι → ℕ)
    (hne : ∀ i, s i ≠ t i) (hv : Valid s t w d c) (i : ι) :
    bad s t w (key d (fun x => x.val)) i +
    bad s t w (key d (fun x => n - x.val)) i ≤ c i := by
  have hp : ∀ x : Fin n, x.val ≤ n := fun x => Nat.le_of_lt x.isLt
  have hm : ∀ x : Fin n, n - x.val ≤ n := fun x => Nat.sub_le _ _
  rcases lt_trichotomy (d (t i)) (d (s i)) with h | h | h
  · have h1 := key_lt hp h
    have h2 := key_lt hm h
    simp [bad, h1, h2]
  · have hc := (hv i).2.2 h.symm
    have hne' : (s i).val ≠ (t i).val := fun he => hne i (Fin.ext he)
    have hs := (s i).isLt
    have ht := (t i).isLt
    by_cases hl : (t i).val < (s i).val
    · have h1 : key d (fun x => x.val) (t i) < key d (fun x => x.val) (s i) := by
        simp only [key, h]
        omega
      have h2 : ¬ key d (fun x => n - x.val) (t i) < key d (fun x => n - x.val) (s i) := by
        simp only [key, h]
        omega
      simpa [bad, h1, h2] using hc
    · have h1 : ¬ key d (fun x => x.val) (t i) < key d (fun x => x.val) (s i) := by
        simp only [key, h]
        omega
      have h2 : key d (fun x => n - x.val) (t i) < key d (fun x => n - x.val) (s i) := by
        simp only [key, h]
        omega
      simpa [bad, h1, h2] using hc
  · have h1 := not_lt_of_gt (key_lt hp h)
    have h2 := not_lt_of_gt (key_lt hm h)
    have hc := (hv i).2.1 h
    simp only [bad, if_neg h1, if_neg h2, hc]
    omega

theorem rounding {n : ℕ} {ι : Type*} [Fintype ι]
    (s t : ι → Fin n) (w : ι → ℕ) (d : Fin n → ℕ) (c : ι → ℕ)
    (hne : ∀ i, s i ≠ t i) (hv : Valid s t w d c) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      2 * backward s t w r ≤ ∑ i, c i := by
  let r₁ : Fin n → ℕ := key d (fun x => x.val)
  let r₂ : Fin n → ℕ := key d (fun x => n - x.val)
  have h₁ : Function.Injective r₁ := by
    apply key_injective
    · intro x
      exact Nat.le_of_lt x.isLt
    · intro x y h
      exact Fin.ext h
  have h₂ : Function.Injective r₂ := by
    apply key_injective
    · intro x
      exact Nat.sub_le _ _
    · intro x y h
      change n - x.val = n - y.val at h
      apply Fin.ext
      have hx := x.isLt
      have hy := y.isLt
      omega
  have hsum : (∑ i, (bad s t w r₁ i + bad s t w r₂ i)) ≤ ∑ i, c i := by
    exact Finset.sum_le_sum (fun i _ => two_ties s t w d c hne hv i)
  rw [Finset.sum_add_distrib] at hsum
  change backward s t w r₁ + backward s t w r₂ ≤ ∑ i, c i at hsum
  by_cases h : backward s t w r₁ ≤ backward s t w r₂
  · exact ⟨r₁, h₁, by omega⟩
  · exact ⟨r₂, h₂, by omega⟩

theorem threshold_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (s t : ι → Fin n) (w : ι → ℕ) (hne : ∀ i, s i ≠ t i) (K : ℕ) :
    (∃ (d : Fin n → ℕ) (c : ι → ℕ), Valid s t w d c ∧ (∑ i, c i) ≤ K) ↔
    (∃ r : Fin n → ℕ, Function.Injective r ∧ 2 * backward s t w r ≤ K) := by
  constructor
  · rintro ⟨d, c, hv, hc⟩
    obtain ⟨r, hr, hcost⟩ := rounding s t w d c hne hv
    exact ⟨r, hr, hcost.trans hc⟩
  · rintro ⟨r, hr, hc⟩
    refine ⟨r, fun i => 2 * bad s t w r i, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_, ?_⟩
      · intro h
        simp [bad, h]
      · intro h
        simp [bad, not_lt_of_gt h]
      · intro h
        exact False.elim (hne i (hr h))
    · rw [← Finset.mul_sum]
      exact hc

end AnchorTAMS
