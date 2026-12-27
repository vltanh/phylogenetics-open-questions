module

public import RowBarrier.Counting

@[expose] public section
namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The finite counting inequalities imply the stronger bound with two explicit
nonnegative correction terms. This is an algebra lemma, not a hypothesis of the
alignment theorems: separation_lower and matching_upper supply all its premises. -/
lemma count_bound (g d p q x y u v sa sb m : ℚ)
    (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (hxu : x + u = p) (hyv : y + v = q)
    (hsa : 2 * x * u ≤ sa) (hsb : 2 * y * v ≤ sb)
    (hm : m ≤ x * q + u * y) :
    2 * g * p * q + (x + y) * (2 * g * p - (2 * g - d) * q - 2 * g * (x + y)) +
      (4 * g - d) * (q - p) * y + (6 * g - d) * x * y ≤
    g * (sa + sb) + 2 * g * p * q - (2 * g - d) * m := by
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hsa hsb) hg
  have h2 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hdg)
  have hu : u = p - x := by linarith
  have hv : v = q - y := by linarith
  rw [hu, hv] at h1
  rw [hu] at h2
  nlinarith

lemma drop_corrections (g d p q x y : ℚ)
    (hg : 0 ≤ g) (hdg : d ≤ 2 * g) (hpq : p ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (4 * g - d) * (q - p) * y + (6 * g - d) * x * y := by
  have h4 : 0 ≤ 4 * g - d := by linarith
  have h6 : 0 ≤ 6 * g - d := by linarith
  exact add_nonneg (mul_nonneg (mul_nonneg h4 (sub_nonneg.mpr hpq)) hy)
    (mul_nonneg (mul_nonneg h6 hx) hy)

theorem score_changes_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (hpq : Fintype.card α ≤ Fintype.card β)
    (a : α → ℕ) (b : β → ℕ) (c e : ℕ) (hce : c ≠ e) :
    baseline g (Fintype.card α) (Fintype.card β) +
      increment g (drift g d (Fintype.card α) (Fintype.card β)) (changes a b c e)
      ≤ score g d a b := by
  have hxu : ((moved a c).card : ℚ) + ((fixed a c).card : ℚ) = Fintype.card α := by
    have h := fixed_moved_card a c
    exact_mod_cast (by omega : (moved a c).card + (fixed a c).card = Fintype.card α)
  have hyv : ((moved b e).card : ℚ) + ((fixed b e).card : ℚ) = Fintype.card β := by
    have h := fixed_moved_card b e
    exact_mod_cast (by omega : (moved b e).card + (fixed b e).card = Fintype.card β)
  have hsa : 2 * ((moved a c).card : ℚ) * ((fixed a c).card : ℚ) ≤
      ((separated a).card : ℚ) := by exact_mod_cast separation_lower a c
  have hsb : 2 * ((moved b e).card : ℚ) * ((fixed b e).card : ℚ) ≤
      ((separated b).card : ℚ) := by exact_mod_cast separation_lower b e
  have hm : ((matched a b).card : ℚ) ≤
      ((moved a c).card : ℚ) * (Fintype.card β : ℚ) +
        ((fixed a c).card : ℚ) * ((moved b e).card : ℚ) := by
    exact_mod_cast matching_upper a b c e hce
  have h := count_bound g d (Fintype.card α) (Fintype.card β)
    (moved a c).card (moved b e).card (fixed a c).card (fixed b e).card
    (separated a).card (separated b).card (matched a b).card hg hdg hxu hyv hsa hsb hm
  have hpqQ : (Fintype.card α : ℚ) ≤ Fintype.card β := by exact_mod_cast hpq
  have hc := drop_corrections g d (Fintype.card α) (Fintype.card β)
    (moved a c).card (moved b e).card hg hdg hpqQ (by positivity) (by positivity)
  rw [score_eq_counts]
  unfold baseline increment drift changes countScore
  push_cast
  linarith

lemma parabola_lower (g D t k : ℚ) (hg : 0 ≤ g) (ht : 0 ≤ t) (htk : t ≤ k) :
    min 0 (k * (D - 2 * g * k)) ≤ t * (D - 2 * g * t) := by
  have hk : 0 ≤ k := le_trans ht htk
  have hcurv : 0 ≤ 2 * g * t * (k - t) :=
    mul_nonneg (mul_nonneg (by positivity) ht) (sub_nonneg.mpr htk)
  by_cases hD : 0 ≤ D - 2 * g * k
  · have hprod : 0 ≤ t * (D - 2 * g * k) := mul_nonneg ht hD
    have hend : 0 ≤ k * (D - 2 * g * k) := mul_nonneg hk hD
    rw [min_eq_left hend]
    nlinarith
  · have hD' : D - 2 * g * k ≤ 0 := le_of_not_ge hD
    have hprod : (k - t) * (D - 2 * g * k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htk) hD'
    have hend : k * (D - 2 * g * k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk hD'
    rw [min_eq_right hend]
    nlinarith

theorem score_budget_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (hpq : Fintype.card α ≤ Fintype.card β)
    (a : α → ℕ) (b : β → ℕ) (c e k : ℕ) (hce : c ≠ e)
    (hk : changes a b c e ≤ k) :
    baseline g (Fintype.card α) (Fintype.card β) +
      min 0 (increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      score g d a b := by
  have h := score_changes_lower g d hg hdg hpq a b c e hce
  have htk : (changes a b c e : ℚ) ≤ k := by exact_mod_cast hk
  have hp := parabola_lower g (drift g d (Fintype.card α) (Fintype.card β))
    (changes a b c e) k hg (by positivity) htk
  unfold increment at *
  linarith

theorem global_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (a : α → ℕ) (b : β → ℕ) :
    d * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) ≤ score g d a b := by
  have hm : ((matched a b).card : ℚ) ≤ (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
    exact_mod_cast matched_le_all a b
  have hweighted := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hdg)
  have hs : 0 ≤ g * ((separated a).card + (separated b).card : ℚ) := by positivity
  rw [score_eq_counts]
  unfold countScore
  nlinarith

theorem strict_barrier (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (hpq : Fintype.card α ≤ Fintype.card β)
    (a : α → ℕ) (b : β → ℕ) (c e k : ℕ) (hce : c ≠ e)
    (hpos : 0 < changes a b c e) (hk : changes a b c e ≤ k)
    (hdrift : 2 * g * k < drift g d (Fintype.card α) (Fintype.card β)) :
    baseline g (Fintype.card α) (Fintype.card β) < score g d a b := by
  have ht : (0 : ℚ) < changes a b c e := by exact_mod_cast hpos
  have htk : (changes a b c e : ℚ) ≤ k := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_left htk (by positivity : 0 ≤ 2 * g)
  have hD : 0 < drift g d (Fintype.card α) (Fintype.card β) - 2 * g * changes a b c e := by
    linarith
  have hprod := mul_pos ht hD
  have h := score_changes_lower g d hg hdg hpq a b c e hce
  unfold increment at h
  linarith

end RowBarrier
