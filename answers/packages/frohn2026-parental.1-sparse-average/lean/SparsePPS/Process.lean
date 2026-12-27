module

public import SparsePPS.Reciprocal

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

variable {K : Insertion} {n H : ℚ}

def change (K : Insertion) (s : ℕ) (f : ℕ → ℚ) :=
  (1-K.success s)*f s + K.success s*((∑ e ∈ K.valid s, f (K.next s e)) / (K.valid s).card)

namespace Regular

variable (hK : Regular K n H)
include hK

lemma compare (s : ℕ) {f g : ℕ → ℚ} (h : ∀ s, f s ≤ g s) :
    change K s f ≤ change K s g := by
  have hs := hK.1 s
  exact add_le_add (mul_le_mul_of_nonneg_left (h s) (sub_nonneg.mpr hs.2.1))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_le_sum fun _ _ => h _) (by positivity)) hs.1)

lemma const (s : ℕ) (x : ℚ) : change K s (fun _ => x) = x := by
  simp only [change, sum_const, nsmul_eq_mul]
  by_cases h : (K.valid s).card = 0
  · rw [(hK.1 s).2.2 h]
    ring
  rw [mul_comm ((K.valid s).card : ℚ), mul_div_cancel_right₀ _ (by exact_mod_cast h)]
  ring

omit hK in
lemma affine (K : Insertion) (s : ℕ) (f : ℕ → ℚ) (a b : ℚ) :
    change K s (fun i => a+b*f i) = change K s (fun _ => a) + b*change K s f := by
  simp only [change, sum_add_distrib, ← mul_sum]
  ring

lemma evolve_unit (f : ℕ → ℚ) (hf : ∀ s, f s ≤ 1) (d s : ℕ) : evolve K f d s ≤ 1 := by
  induction d generalizing s with
  | zero => exact hf s
  | succ d ih => exact (hK.compare s ih).trans_eq (hK.const s 1)

lemma charge_le (s : ℕ) (hn : 0 < n) (hh : 0 ≤ H) (hs : 2*K.loss s ≤ n) :
    change K s K.loss ≤ K.loss s + 40*H := by
  obtain ⟨hc, D, V, size, he, hd, hv, hsize, hnext⟩ := hK.2.2 s hs
  have hb : (∑ e ∈ K.valid s, size e.2) ≤ ((K.valid s).card : ℚ)*(40*H) := by
    calc
      _ ≤ ∑ e ∈ D ×ˢ V, size e.2 :=
        sum_le_sum_of_subset_of_nonneg he fun e hem _ => hv _ (mem_product.mp hem).2
      _ = (D.card : ℚ) * ∑ v ∈ V, size v := by simp [sum_product]
      _ ≤ (D.card : ℚ)*(n*H) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ ≤ 5*n/2 * (n*H) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hc hh]
  have hpos : 0 < ((K.valid s).card : ℚ) := by nlinarith
  have hx : (∑ e ∈ K.valid s, K.loss (K.next s e)) / (K.valid s).card ≤ K.loss s + 40*H := by
    rw [div_le_iff₀ hpos]
    refine (sum_le_sum hnext).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith
  unfold change
  have h₁ := mul_le_mul_of_nonneg_left hx (hK.1 s).1
  linarith [mul_le_mul_of_nonneg_right (hK.1 s).2.1 hh]

lemma propagate (f : ℕ → ℚ) (a b : ℚ) (ha : 0 ≤ a) (hb : 2 ≤ b)
    (hn : 0 < n) (hh : 0 ≤ H) (hf : ∀ s, f s ≤ 1)
    (h : ∀ s, 2*K.loss s ≤ n → f s ≤ (a+b*K.loss s)/n) (d s : ℕ) :
    evolve K f d s ≤ (a+b*(K.loss s+40*d*H))/n := by
  induction d generalizing s with
  | zero =>
    rw [evolve]
    by_cases hg : 2*K.loss s ≤ n
    · simpa using h s hg
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact (hf s).trans ((one_le_div hn).mpr (by nlinarith [hK.2.1 s]))
  | succ d ih =>
    by_cases hg : 2*K.loss s ≤ n
    · let C := (a+b*(40*d*H))/n
      have hle (i : ℕ) : evolve K f d i ≤ C+(b/n)*K.loss i :=
        (ih i).trans_eq (by unfold C; ring)
      refine (hK.compare s hle).trans ?_
      rw [affine, hK.const]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hK.charge_le s hn hh hg)
        (show 0 ≤ b/n from div_nonneg (by linarith) hn.le))).trans_eq ?_
      unfold C
      push_cast
      ring
    refine (hK.evolve_unit f hf (d+1) s).trans ((one_le_div hn).mpr ?_)
    have hle : 0 ≤ b*(40*((d+1 : ℕ) : ℚ)*H) := by
      have : 0 ≤ b := by linarith
      positivity
    nlinarith [hK.2.1 s]

end Regular

theorem sparse_average (K : Insertion) (n H p a b : ℚ) (P : ℕ → FiniteLaw)
    (score err : ℕ → ℕ → ℚ) (d s : ℕ) (hn : 0 < n) (hh : 0 ≤ H) (hp : 0 < p)
    (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : Regular K n H) (hs : K.loss s = 0)
    (h : LabelTest K n p a b P score err) :
    evolve K (fun s => mean (P s) (fun z => relative (err s z) (score s z))) d s ≤
      (8*a/p + (2+8*b/p)*(40*d*H))/n := by
  let f := fun i => mean (P i) (fun z => relative (err i z) (score i z))
  have hf (i : ℕ) : f i ≤ 1 := by
    refine (P i).maxima fun z hz => ?_
    exact relative_unit (h.1 i z hz).1 (h.1 i z hz).2
  have he (i : ℕ) (hi : 2*K.loss i ≤ n) :
      f i ≤ (8*a/p + (2+8*b/p)*K.loss i)/n := by
    obtain ⟨k,X,hk,hx,hz⟩ := h.2 i hi
    have hl := hK.2.1 i
    refine (paired_bound (P i) X k p n (a+b*K.loss i) (score i) (err i) hp hp' hn
      (by positivity) hk hx (fun z ht => ⟨(h.1 i z ht).2, hz z ht⟩)).trans ?_
    apply div_le_div_of_nonneg_right _ hn.le
    exact le_trans (le_add_of_nonneg_right (show 0 ≤ 2*K.loss i by positivity)) (le_of_eq (by ring))
  have ht := hK.propagate f (8*a/p) (2+8*b/p) (by positivity)
    (le_add_of_nonneg_right (by positivity)) hn hh hf he d s
  rwa [hs, zero_add] at ht

end SparsePPS
