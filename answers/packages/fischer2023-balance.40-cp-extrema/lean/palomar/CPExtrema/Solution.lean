module
public import CPExtrema.Main
public noncomputable section
namespace CPExtremaChallenge
open Filter Topology
open CPExtrema
open scoped BigOperators

theorem low_recurrence (n : ℕ) (hn : 1 ≤ n) :
    low (2*n) = (low n).choose 2 + low n + 1 ∧
    low (2*n+1) = (low (n+1)).choose 2 + low n + 1 :=
  CPExtrema.low_recurrence n hn

theorem high_recurrence (n : ℕ) (hn : 1 ≤ n) :
    high (n+1) = (high n).choose 2 + 2 :=
  CPExtrema.high_recurrence n hn

theorem max_low_power (n : ℕ) (hn : 2 ≤ n) : high n = 1 + low (2^(n-2)) :=
  CPExtrema.max_low_power n hn

theorem escapeLimit (x : ℝ) (hx : 3/4≤x) :
    Tendsto (fun k : ℕ => ((H^[k]) x)^((2:ℝ)⁻¹^k)) atTop (𝓝 (coordinate x)) ∧
    coordinate (H x)=(coordinate x)^2 :=
  CPExtrema.escapeLimit x hx

theorem coordinate_shift_le {a d : ℝ} (ha : 3/4 ≤ a) (hd : 0 ≤ d)
    (h : c ≤ d*(2*a-1)+d^2) : coordinate a ≤ a+d :=
  CPExtrema.coordinate_shift_le ha hd h

theorem roundingGap (x : ℝ) (hx : x=3/4 ∨ 5/4≤x) :
    x<coordinate x ∧ coordinate x<x+1/2 :=
  CPExtrema.roundingGap x hx

theorem coordinate_inverse_error (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ coordinate x-x-c/(2*coordinate x) ∧
      coordinate x-x-c/(2*coordinate x) ≤ 4/(coordinate x)^3 :=
  CPExtrema.coordinate_inverse_error x hx

theorem minimumFloor (P : ℝ → ℝ) (hP : MinScale P) (n : ℕ) (hn : 1≤n) :
    (low n : ℤ)=⌊2*L P n-1/2⌋ :=
  CPExtrema.minimumFloor P hP n hn

theorem maximumFloor (β : ℝ) (hβ : MaxScale β) (n : ℕ) (hn : 2≤n) :
    (high n : ℤ)=⌊2*M β n+1/2⌋ :=
  CPExtrema.maximumFloor β hβ n hn

theorem additiveCorrections (P : ℝ → ℝ) (β : ℝ) (hp : MinScale P) (hb : MaxScale β) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      |(low n : ℝ)-(2*L P n-1/2-c/L P n)| ≤ C/(L P n)^3 ∧
      |(high n : ℝ)-(2*M β n+1/2-c/M β n)| ≤ C/(M β n)^3 :=
  CPExtrema.additiveCorrections P β hp hb

theorem modularState (m n : ℕ) (hm : 3 ≤ m) (ho : Odd m) (hn : 1 ≤ n) :
    (residues n m).1 < m ∧ (residues n m).2 < m ∧
      ((residues n m).1+1)%m=low n%m ∧ ((residues n m).2+1)%m=low (n+1)%m :=
  CPExtrema.modularState m n hm ho hn

end CPExtremaChallenge
