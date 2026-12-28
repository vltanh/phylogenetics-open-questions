module

public import WickedForests.Law

set_option autoImplicit false

@[expose] public noncomputable section
namespace WickedForests
open Real Filter
open scoped Topology

/-- An exponential-series term supplies a uniform logarithmic lower
bound, including sequences with vanishing cherry density. -/
theorem Proofs.growth_bounds (n k m b : ℕ) (hn : 1 ≤ n) (hb : 0 < b)
    (lo : k.factorial ≤ 2*m) (hi : m ≤ b^n * n^k) :
    (k:ℝ) * log n - 2*n ≤ log m ∧ log m ≤ (k:ℝ)*log n + n*log b := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have fp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have mp : (0:ℝ) < m := by
    have := Nat.factorial_pos k
    exact_mod_cast (show 0 < m by omega)
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have small := log_le_log (div_pos (pow_pos np k) fp)
    (pow_div_factorial_le_exp (n:ℝ) np.le k)
  rw [log_div (by positivity) fp.ne',log_pow,log_exp] at small
  have low := log_le_log fp (show (k.factorial:ℝ) ≤ 2*m by exact_mod_cast lo)
  rw [log_mul (by norm_num) mp.ne'] at low
  have high := log_le_log mp (show (m:ℝ) ≤ (b:ℝ)^n * (n:ℝ)^k by exact_mod_cast hi)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at high
  constructor <;> linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem Proofs.growth_rate (k m : ℕ → ℕ) (b : ℕ) (hb : 0 < b)
    (sandwich : ∀ᶠ n in atTop, (k n).factorial ≤ 2*m n ∧ m n ≤ b^n * n^(k n))
    (a : ℝ) (limit : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n => log (m n) / ((n:ℝ)*log n)) atTop (𝓝 a) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lower := limit.sub (h.const_div_atTop 2)
  have upper := limit.add (h.const_div_atTop (log b))
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [sandwich,eventually_ge_atTop 2] with n bound hn
    have e := (Proofs.growth_bounds n (k n) (m n) b (by omega) hb bound.1 bound.2).1
    have np : 1 < (n:ℝ) := by exact_mod_cast hn
    have ln := log_pos np
    simp only [Function.comp_apply]
    field_simp
    linarith
  · filter_upwards [sandwich,eventually_ge_atTop 2] with n bound hn
    have e := (Proofs.growth_bounds n (k n) (m n) b (by omega) hb bound.1 bound.2).2
    have np : 1 < (n:ℝ) := by exact_mod_cast hn
    have ln := log_pos np
    simp only [Function.comp_apply]
    field_simp
    linarith

/-- Perturbing each topology probability by at most the coupling error
reduces a strict gap by at most twice that error. -/
theorem Proofs.gap_stability (p q p' q' e d : ℝ) (gap : p+d ≤ q) (small : 2*e < d)
    (own : |p'-p| ≤ e) (rival : |q'-q| ≤ e) : p' < q' := by
  linarith [(abs_le.mp own).2,(abs_le.mp rival).1]

theorem Proofs.cherry_separation (p q c d : ℝ) (gap : p+d ≤ q) (positive : 0 ≤ d)
    (triple : c ≤ 1/3) :
    2*d/3 ≤ q*(1-p)*(1-c) - p*(1-q)*(1-c) := by
  calc
    _ ≤ (q-p)*(1-c) := by nlinarith
    _ = _ := by ring

/-- Mutually strict frequency maxima recover a specified involution.
At most one leaf is a singleton. -/
theorem Proofs.mutual_best {V : Type} (mate : V → V) (score : V → V → ℝ)
    (involutive : Function.Involutive mate)
    (single : ∀ i j, mate i = i → mate j = j → i = j)
    (margin : ∀ i, mate i ≠ i → ∀ j, j ≠ i → j ≠ mate i → score i j < score i (mate i))
    (a b : V) :
    (a ≠ b ∧ (∀ j, j ≠ a → j ≠ b → score a j < score a b) ∧
      (∀ j, j ≠ b → j ≠ a → score b j < score b a)) ↔ a ≠ b ∧ mate a = b := by
  constructor
  · rintro ⟨ne,left,right⟩
    refine ⟨ne,?_⟩
    by_contra other
    by_cases e : mate a = a
    · have hb : mate b ≠ b := fun h => ne (single a b e h)
      have hm : mate b ≠ a := fun h => other (by rw [← h,involutive b])
      exact (right _ hb hm).not_ge (margin b hb a ne hm.symm).le
    · exact (left _ e other).not_ge (margin a e b ne.symm (Ne.symm other)).le
  · rintro ⟨ne,rfl⟩
    have hm := involutive a
    refine ⟨ne,margin a ne.symm,?_⟩
    simpa only [hm] using margin (mate a) (by rw [hm]; exact ne)

end WickedForests
