module

public import QuartetErrors.Defs

@[expose] public section

namespace QuartetErrors

theorem fin_three : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide

lemma spoke_prob {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) : Prob (spoke t) := by
  constructor
  · intro i
    fin_cases i <;> simp [spoke] <;> linarith
  · simp [total, spoke]
    ring

lemma reset_stochastic {e : ℝ} {r : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hr : Prob r) : Stochastic (reset e r) := by
  intro i
  constructor
  · intro j
    unfold reset
    have her := mul_nonneg he (hr.1 j)
    split_ifs <;> linarith
  · have hsum := hr.2
    unfold total at hsum ⊢
    have hscaled := congrArg (fun x : ℝ => e * x) hsum
    fin_cases i <;> simp [reset] <;> nlinarith

lemma reset_error {e : ℝ} {r : Vec} (he : 0 ≤ e) (hr : Prob r) :
    ErrorBound e (reset e r) := by
  intro i
  simp only [reset]
  exact le_add_of_nonneg_right (mul_nonneg he (hr.1 i))

lemma apply_reset {e : ℝ} {r p : Vec} (hp : Prob p) (j : Fin 3) :
    applyChannel (reset e r) p j = (1 - e) * p j + e * r j := by
  have hsum := hp.2
  unfold total at hsum
  have hscaled := congrArg (fun x : ℝ => x * (e * r j)) hsum
  rcases fin_three j with rfl | rfl | rfl <;> simp [applyChannel, reset] <;> nlinarith

/-- Paper Lemma 1. A conditional error cap is exactly a survival-mass constraint. -/
theorem reachable_iff {e : ℝ} {p q : Vec}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hp : Prob p) (hq : Prob q) :
    Reachable e p q ↔ ∀ j, (1 - e) * p j ≤ q j := by
  constructor
  · rintro ⟨M, hM, hb, hMmap⟩ j
    have hp0 := hp.1 0
    have hp1 := hp.1 1
    have hp2 := hp.1 2
    have hm0 := (hM 0).1 j
    have hm1 := (hM 1).1 j
    have hm2 := (hM 2).1 j
    have hdiag := mul_le_mul_of_nonneg_left (hb j) (hp.1 j)
    have hsum := congrFun hMmap j
    unfold applyChannel at hsum
    rcases fin_three j with rfl | rfl | rfl
    · nlinarith [hb 0, mul_nonneg hp1 hm1, mul_nonneg hp2 hm2]
    · nlinarith [hb 1, mul_nonneg hp0 hm0, mul_nonneg hp2 hm2]
    · nlinarith [hb 2, mul_nonneg hp0 hm0, mul_nonneg hp1 hm1]
  · intro hdom
    by_cases hz : e = 0
    · have hpq : p = q := by
        have hs := hp.2
        have ht := hq.2
        have h0 := hdom 0
        have h1 := hdom 1
        have h2 := hdom 2
        unfold total at hs ht
        subst e
        funext j
        fin_cases j <;> norm_num at h0 h1 h2 ⊢ <;> linarith
      refine ⟨reset 0 q, reset_stochastic (by norm_num) (by norm_num) hq,
        ?_, ?_⟩
      · simpa [hz] using reset_error (by norm_num : (0 : ℝ) ≤ 0) hq
      · funext j
        rw [apply_reset hp]
        simp [hpq]
    · have hep : 0 < e := lt_of_le_of_ne he (Ne.symm hz)
      let r : Vec := fun j => (q j - (1 - e) * p j) / e
      have hr : Prob r := by
        constructor
        · intro j
          exact div_nonneg (sub_nonneg.mpr (hdom j)) he
        · have hs := hp.2
          have ht := hq.2
          unfold total at hs ht ⊢
          have hscaled := congrArg (fun x : ℝ => e * x) hs
          dsimp [r]
          field_simp [hz]
          nlinarith
      refine ⟨reset e r, reset_stochastic he he1 hr, reset_error he hr, ?_⟩
      funext j
      rw [apply_reset hp]
      dsimp [r]
      field_simp [hz]
      ring

lemma rotate_prob {q : Vec} (hq : Prob q) : Prob (rotate q) := by
  constructor
  · intro i
    fin_cases i
    · simpa [rotate] using hq.1 1
    · simpa [rotate] using hq.1 2
    · simpa [rotate] using hq.1 0
  · have h := hq.2
    simp [total, rotate] at h ⊢
    linarith

end QuartetErrors
