module

public import SparsePPS.Process

open scoped Classical

@[expose] public noncomputable section

namespace SparsePPS

open Finset

private lemma first_moment (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p : ℚ)
    (hx : BinomialCount P X k p) :
    mean P (fun z => (X z : ℚ)) = k*p := by
  have he : mean P (fun z => (X z : ℚ)) =
      ∑ x ∈ range (k+1), probability k p x * (x : ℚ) := by
    unfold mean
    have hm : ∀ z ∈ P.support, X z ∈ range (k+1) :=
      fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hx.1 z hz))
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun x h => ?_
    rw [← hx.2 x (Nat.le_of_lt_succ (mem_range.mp h)), sum_mul]
    refine sum_congr rfl fun z hz => ?_
    simp only [(mem_filter.mp hz).2]
  rw [he, sum_range_succ']
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hd (x : ℕ) : probability (k+1) p (x+1) * ((x+1 : ℕ) : ℚ) =
        ((k+1 : ℕ) : ℚ) * p * probability k p x := by
      have h := scale_bin k x p
      push_cast
      field_simp at h
      linarith
    simp only [hd, ← mul_sum, bin_total, mul_one]

private lemma random_point {i e T : ℚ} {X : ℕ} (ht : 0 ≤ T) (he : 0 ≤ e)
    (hi : i = 0 ∨ 1 ≤ i) (h : (X : ℚ) ≤ i) (hcap : e ≤ i) :
    T * relative e i ≤
    4*e + 2*(T^2*(1/((X : ℚ)+1)) + (-2*T + ((X : ℚ)+1))) := by
  let x := (X : ℚ)+1
  have hx : 0 < x := by unfold x; positivity
  have hsq : T^2*(1/x) + (-2*T+x) = (T-x)^2/x := by field_simp; ring
  rw [hsq]
  by_cases hbig : T ≤ 2*x
  · have hle := mul_le_mul_of_nonneg_left (ratio_point hi h he le_rfl) ht
    refine hle.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    change T * (2*e*(1/x)) ≤ _
    field_simp
    nlinarith
  have ha := mul_le_mul_of_nonneg_left (relative_unit hcap hi) ht
  rw [mul_one] at ha
  refine ha.trans (le_add_of_nonneg_of_le (by positivity) ?_)
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr (not_le.mp hbig).le) (show 0 ≤ 2*T-x by linarith)]

theorem expected_pairing (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p n : ℚ)
    (i e : ℕ → ℚ) (hp : 0 < p) (hp' : p ≤ 1) (hn : 0 < n)
    (hk : n ≤ 4*((k : ℚ)+1)) (hx : BinomialCount P X k p)
    (hs : ∀ z ∈ P.support, (i z = 0 ∨ 1 ≤ i z) ∧ (X z : ℚ) ≤ i z ∧
        0 ≤ e z ∧ e z ≤ i z) :
    mean P (fun z => relative (e z) (i z)) ≤ (16*mean P e+8)/p/n := by
  let T : ℚ := (k+1 : ℚ)*p
  have ht : 0 < T := by unfold T; positivity
  have hle := P.mono (f := fun z => T * relative (e z) (i z))
    (g := fun z => 4*e z + 2*(T^2*(1/((X z : ℚ)+1)) + (-2*T + ((X z : ℚ)+1)))) (by
      intro z hz
      obtain ⟨hi,hx,he,hc⟩ := hs z hz
      exact random_point ht.le he hi hx hc)
  rw [P.scale, P.add, P.scale, P.scale, P.add, P.scale, P.add,
    P.const, P.add, P.const, reciprocal_law P X k p hp hx, first_moment P X k p hx] at hle
  have hr : T^2*((1-(1-p)^(k+1))/((k+1 : ℚ)*p)) ≤ T := by
    change T^2*((1-(1-p)^(k+1))/T) ≤ T
    field_simp
    nlinarith [mul_nonneg ht.le (pow_nonneg (sub_nonneg.mpr hp') (k+1))]
  have h₁ : mean P (fun z => relative (e z) (i z)) ≤ (4*mean P e + 2)/T := by
    rw [le_div_iff₀ ht, mul_comm]
    unfold T at *
    linarith
  have hn' : 0 ≤ mean P e := by
    rw [← P.const 0]
    exact P.mono fun z hz => (hs z hz).2.2.1
  refine h₁.trans ?_
  unfold T
  field_simp
  nlinarith

theorem expected_average (K : Insertion) (n H p a b : ℚ) (P : ℕ → FiniteLaw)
    (score err : ℕ → ℕ → ℚ) (d s : ℕ) (hn : 0 < n) (hh : 0 ≤ H) (hp : 0 < p)
    (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : Regular K n H) (hs : K.loss s = 0)
    (h₁ : ∀ t, ∀ z ∈ (P t).support, (score t z = 0 ∨ 1 ≤ score t z) ∧
      0 ≤ err t z ∧ err t z ≤ score t z)
    (h₂ : ∀ t, 2*K.loss t ≤ n →
      ∃ (k : ℕ) (X : ℕ → ℕ), n ≤ 4*((k : ℚ)+1) ∧ BinomialCount (P t) X k p ∧
        (∀ z ∈ (P t).support, (X z : ℚ) ≤ score t z) ∧ mean (P t) (err t) ≤ a+b*K.loss t) :
    evolve K (fun t => mean (P t) (fun z => relative (err t z) (score t z))) d s ≤
      ((16*a+8)/p + (2+16*b/p)*(40*d*H))/n := by
  let f := fun t => mean (P t) (fun z => relative (err t z) (score t z))
  have hf (t : ℕ) : f t ≤ 1 := by
    refine (P t).maxima fun z hz => ?_
    exact relative_unit (h₁ t z hz).2.2 (h₁ t z hz).1
  have he (t : ℕ) (ht : 2*K.loss t ≤ n) :
      f t ≤ ((16*a+8)/p + (2+16*b/p)*K.loss t)/n := by
    obtain ⟨k,X,hk,hx,hz,hc⟩ := h₂ t ht
    have hl := hK.2.1 t
    refine (expected_pairing (P t) X k p n (score t) (err t) hp hp' hn hk hx
      (fun z hz' => ⟨(h₁ t z hz').1, hz z hz', (h₁ t z hz').2⟩)).trans ?_
    apply div_le_div_of_nonneg_right _ hn.le
    field_simp
    nlinarith
  have ht := hK.propagate f ((16*a+8)/p) (2+16*b/p) (by positivity)
    (le_add_of_nonneg_right (by positivity)) hn hh hf he d s
  rwa [hs, zero_add] at ht

end SparsePPS
