module
public import Growth.Deletions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Relative asymptotics for a growing number of omitted leaves -/
@[expose] public section
namespace LeafGrowth.Deletions
open Filter Topology SampleSize

/-- Largest number of k-leaf shapes in a single n-leaf host. -/
noncomputable def maximum (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ t : Tree, leaves t = n ∧ m = (layer t k).card}

private theorem finite_bounds (n d : ℕ) (hn : 3 ≤ n) (hd : d ≤ n) :
    2^d * ((n-3)/3).choose d ≤ maximum n (n-d) ∧
    maximum n (n-d) ≤ ((2*n-1)/3+d-1).choose d := by
  let A := {m : ℕ | ∃ t : Tree, leaves t = n ∧ m = (layer t (n-d)).card}
  have hi (m : ℕ) (hm : m ∈ A) : m ≤ ((2*n-1)/3+d-1).choose d := by
    obtain ⟨t,rfl,rfl⟩ := hm
    exact deletion_upper t d (by omega) hd
  obtain ⟨t,ht,hl⟩ := deletion_lower n hn
  have hmem : (layer t (n-d)).card ∈ A := ⟨t,ht,rfl⟩
  exact ⟨(hl d).trans (le_csSup ⟨_,hi⟩ hmem),csSup_le ⟨_,hmem⟩ hi⟩

private theorem powers (n d : ℕ) (hn : 3 ≤ n) (hd : d ≤ n) :
    (2*((n-3)/3+1-d))^d ≤ d.factorial * maximum n (n-d) ∧
    d.factorial * maximum n (n-d) ≤ ((2*n-1)/3+d-1)^d := by
  obtain ⟨hlo,hhi⟩ := finite_bounds n d hn hd
  constructor
  · rw [mul_pow]
    calc
      _ ≤ 2^d * (((n-3)/3).descFactorial d) := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
      _ = d.factorial * (2^d * ((n-3)/3).choose d) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hlo
  · calc
      _ ≤ d.factorial * _ := Nat.mul_le_mul_left _ hhi
      _ = _ := (Nat.descFactorial_eq_factorial_mul_choose ..).symm
      _ ≤ _ := Nat.descFactorial_le_pow ..

private theorem relative_bounds (n d : ℕ) (hn : 3 ≤ n) (hd : d ≤ n) :
    let R := ((d.factorial * maximum n (n-d) : ℕ) : ℝ) / (2*(n:ℝ)/3)^d
    1 - 5*(d:ℝ)^2/n ≤ R ∧ R ≤ Real.exp (2*(d:ℝ)^2/n) := by
  dsimp only
  obtain ⟨hl,hu⟩ := powers n d hn hd
  let lo := 2*((n-3)/3+1-d)
  let hi := (2*n-1)/3+d-1
  change lo^d ≤ _ at hl
  change _ ≤ hi^d at hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let B : ℝ := 2*n/3
  have hB : 0 < B := by dsimp [B]; positivity
  have hl' : ((lo:ℝ)/B)^d ≤ ((d.factorial * maximum n (n-d) : ℕ):ℝ)/B^d := by
    rw [div_pow]; gcongr; exact_mod_cast hl
  have hu' : ((d.factorial * maximum n (n-d) : ℕ):ℝ)/B^d ≤ ((hi:ℝ)/B)^d := by
    rw [div_pow (hi:ℝ) B]; gcongr; exact_mod_cast hu
  by_cases hdz : d = 0
  · subst d; simpa using And.intro hl' hu'
  have loNat : 2*n ≤ 3*lo+10*d := by dsimp [lo]; omega
  have hiNat : 3*hi ≤ 2*n+3*d := by dsimp [hi]; omega
  have loReal : (2:ℝ)*n ≤ 3*lo+10*d := by exact_mod_cast loNat
  have hiReal : (3:ℝ)*hi ≤ 2*n+3*d := by exact_mod_cast hiNat
  have hlo : -(5*(d:ℝ)/n) ≤ (lo:ℝ)/B-1 := by
    dsimp [B]; field_simp; linarith
  have hhi : (hi:ℝ)/B-1 ≤ 2*(d:ℝ)/n := by
    dsimp [B]; field_simp; linarith
  have hnon : 0 ≤ (lo:ℝ)/B := by positivity
  have hnon' : 0 ≤ (hi:ℝ)/B := by positivity
  have mlo := mul_le_mul_of_nonneg_left hlo (show (0:ℝ) ≤ d by positivity)
  have mhi := mul_le_mul_of_nonneg_left hhi (show (0:ℝ) ≤ d by positivity)
  constructor
  · apply le_trans _ hl'
    have bern := one_add_mul_le_pow (a := (lo:ℝ)/B-1) (by linarith) d
    rw [show 1+((lo:ℝ)/B-1) = lo/B by ring] at bern
    apply le_trans _ bern
    linarith [show (d:ℝ) * -(5*d/n) = -(5*(d:ℝ)^2/n) by ring]
  · apply le_trans hu'
    calc
      _ ≤ (Real.exp ((hi:ℝ)/B-1))^d := by
        apply pow_le_pow_left₀ hnon'
        linarith [Real.add_one_le_exp ((hi:ℝ)/B-1)]
      _ = _ := (Real.exp_nat_mul _ d).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith [show (d:ℝ) * (2*d/n) = 2*(d:ℝ)^2/n by ring])

/-- For every integer sequence d with d²/n tending to zero, the largest
(n-d)-leaf deck is asymptotic to (2n/3)^d / d!. -/
theorem sparse_asymptotic (d : ℕ → ℕ)
    (hd : Tendsto (fun n : ℕ => (d n : ℝ)^2/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (((d n).factorial * maximum n (n-d n) : ℕ):ℝ) /
      (2*(n:ℝ)/3)^(d n)) atTop (𝓝 1) := by
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub (hd.const_mul 5)
  have hhi := Real.continuous_exp.continuousAt.tendsto.comp (hd.const_mul 2)
  have hs : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ d n ≤ n := by
    filter_upwards [eventually_ge_atTop (3:ℕ), hd.eventually_lt_const (by norm_num : (0:ℝ) < 1)]
      with n hn he
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have lt := (div_lt_one hn').mp he
    have hs' : (d n)^2 < n := by exact_mod_cast lt
    exact ⟨hn,by nlinarith [Nat.zero_le (d n)]⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => 1-5*(d n:ℝ)^2/n)
      (h := fun n : ℕ => Real.exp (2*(d n:ℝ)^2/n))
  · simpa [mul_div_assoc] using hlo
  · simpa [Function.comp_def,mul_div_assoc] using hhi
  · filter_upwards [hs] with n hn using (relative_bounds n (d n) hn.1 hn.2).1
  · filter_upwards [hs] with n hn using (relative_bounds n (d n) hn.1 hn.2).2

end LeafGrowth.Deletions
