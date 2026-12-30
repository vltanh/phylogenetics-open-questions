module

public import StarMoments.PositiveTables

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n k m : ℕ}

/-- `cor:optimal` The leaf budget bounds the product of the matching and independent set sizes. -/
theorem packing_exponent_le (hn : 2*k + m ≤ n) : k*m ≤ n^2/8 := by
  have hi : (8:ℤ) * (k*m) ≤ (2*k + m)^2 := by
    nlinarith [sq_nonneg ((2:ℤ)*k - m)]
  have h : 8 * (k*m) ≤ (2*k + m)^2 := by exact_mod_cast hi
  have h' := h.trans (Nat.pow_le_pow_left hn 2)
  omega

/-- `cor:optimal` Rounding n/4 to the nearest integer attains the exponent bound. -/
theorem packing_exponent (hn : 3 ≤ n) :
    0 < (n+2)/4 ∧ 0 < n - 2*((n+2)/4) ∧
    2*((n+2)/4) + (n - 2*((n+2)/4)) = n ∧
    (n+2)/4 * (n - 2*((n+2)/4)) = n^2/8 := by
  let k := (n+2)/4
  let m := n - 2*k
  have he : 2*k + m = n := by dsimp [m, k]; omega
  have ha : 2*k ≤ m + 2 := by dsimp [m, k]; omega
  have hb : m ≤ 2*k + 2 := by dsimp [m, k]; omega
  have hc : n^2 ≤ 8 * (k*m) + 4 := by
    have hi : (2*k:ℤ) ≤ m + 2 := by exact_mod_cast ha
    have hj : (m:ℤ) ≤ 2*k + 2 := by exact_mod_cast hb
    rw [← he]
    have hw : ((2*k:ℤ) + m)^2 ≤ 8 * (k*m:ℤ) + 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
    exact_mod_cast hw
  refine ⟨by omega, by omega, he, le_antisymm (packing_exponent_le he.le) ?_⟩
  change n^2/8 ≤ k*m
  omega

/-- `cor:optimal` Midpoint closure on normalized profiles suffices for the optimized bound. -/
theorem rejection_floor {T : Type} [Fintype T] (hn : 3 ≤ n)
    (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, normalized q → normalized r →
      ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    2 ^ (n^2/8) ≤ Fintype.card T := by
  obtain ⟨hk,hm,hsize,hexp⟩ := packing_exponent hn
  rw [← hexp]
  apply rejection_count hk hm hsize.le (fun j q => normalized q → P j q)
  · intro q hq
    simp [hdesc q hq,hq]
  · intro j q r hq hr
    push Not at hq hr
    exact fun h => hconv j q r hq.1 hr.1 hq.2 hr.2
      (h ⟨by norm_num [meanProfile,hq.1.1,hr.1.1],
        fun A hA => by rw [meanProfile,hq.1.2 A hA,hr.1.2 A hA,zero_add,zero_div]⟩)

/-- `cor:optimal` A halfspace description on normalized profiles needs at least 2^⌊n²/8⌋ tests. -/
theorem halfspace_floor {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ (n^2/8) ≤ Fintype.card T := by
  obtain ⟨hk,hm,hsize,hexp⟩ := packing_exponent hn
  rw [← hexp]
  exact halfspace_count hk hm hsize.le c b hdesc

/-- `cor:optimal` The facet family obeys the optimized lower bound. -/
theorem rows_floor (hn : 3 ≤ n) :
    2 ^ (n^2/8) ≤ (fullRows n).card := by
  obtain ⟨hk,hm,hsize,hexp⟩ := packing_exponent hn
  rw [← hexp]
  exact rows_lower_bound hk hm hsize.le

/-- `cor:optimal` For n ≥ 6, strictly positive laws require at least 2^(⌊n²/8⌋ − 1) halfspaces. -/
theorem positive_floor {T : Type} [Fintype T] (hn : 6 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ (n^2/8 - 1) ≤ Fintype.card T := by
  let k := (n+2)/4
  let m := n - 2*k
  obtain ⟨_,hm,hsize,hexp⟩ := packing_exponent (n := n) (by omega)
  change 0 < m at hm
  change 2*k + m = n at hsize
  change k*m = n^2/8 at hexp
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hm' : 2 ≤ m := by dsimp [m,k]; omega
  have hkm : k + m ≤ k*m := by
    have hi : (2:ℤ) ≤ k := by exact_mod_cast hk
    have hj : (2:ℤ) ≤ m := by exact_mod_cast hm'
    have hh : (k:ℤ) + m ≤ k*m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
    exact_mod_cast hh
  have htest := positive_count (k := k-1) hm (by omega) c b hdesc
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),hexp] at htest
  have hc : (2:ℕ)^(k-1+m) ≤ 2^(n^2/8-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : (2:ℕ)^(n^2/8) = 2^(n^2/8-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n^2/8)]
  omega

end StarMoments
