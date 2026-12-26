module
public import WatermanScan.Bounds
public noncomputable section

namespace WatermanScanChallenge
open WatermanScan
open scoped BigOperators

theorem gap_increments (m d : ℕ) (hm : 0 < m) (hd : 1 ≤ d) (hn : d+1 < 16*m) :
    0 < gap m (d+2) - gap m (d+1) ∧
    gap m (d+2) - gap m (d+1) < gap m (d+1) - gap m d :=
  WatermanScan.gap_increments m d hm hd hn

theorem fixed_substitutions (m : ℕ) (hm : 0< m) :
    sub m 1=128*(m:ℤ)^2 ∧ sub m (2*m)=96*(m:ℤ)^2 ∧
    sub m (2*m+1)=8192*(m:ℤ)^2 :=
  WatermanScan.fixed_substitutions m hm

theorem prefix_paths (m i : ℕ) (hm : 0< m) (lo : 10*m≤ i) (hi : i≤11*m) :
    (∀ h, h≤2*m → optimum m i h=«prefix» m h+gap m (i-h)) ∧
    (∀ j, 2*m< j → j≤9*m →
      IsLeast {c : ℤ | ∃ h : ℕ, h≤2*m ∧ c=«prefix» m h+gap m (i-h)+gap m (j-h)}
        (optimum m i j)) :=
  WatermanScan.prefix_paths m i hm lo hi

theorem curve_expansion (m i h j : ℕ) (hm : 0< m) (lo : 10*m≤ i) (hi : i≤11*m)
    (small : h≤2*m) (past : h< j) :
    curve m i h j=common m i j+2*(h:ℤ)*((j:ℤ)-(14*m-i))-2*(h:ℤ)^2-
      (if h=2*m then shock m else 0) :=
  WatermanScan.curve_expansion m i h j hm lo hi small past

theorem ordinary_difference (t h l j : ℤ) :
    (2*h*(j-t)-2*h^2)-(2*l*(j-t)-2*l^2)=2*(l-h)*(t+h+l-j) :=
  WatermanScan.ordinary_difference t h l j

theorem fresh_premium (m d : ℕ) (hd : 0< d) :
    gap m d + gap m 1 - gap m (d+1)=opener m+2*d :=
  WatermanScan.fresh_premium m d hd

theorem probe_ceiling (n j : ℕ) (score : ℕ → ℕ → ℤ) (strict eager : Bool) :
    (replay n score strict eager j).probed.length ≤ j-1 :=
  WatermanScan.probe_ceiling n j score strict eager

theorem lazy_rectangle (m : ℕ) (hm : 0< m) (strict : Bool) :
    (m+1)^2*(2*m-1) ≤ rectangle m strict :=
  WatermanScan.lazy_rectangle m hm strict

theorem eager_rectangle (m : ℕ) (hm : 0< m) (strict : Bool) :
    (m+1)*(2*m)*(2*m-1)/2 ≤ early m strict :=
  WatermanScan.eager_rectangle m hm strict

end WatermanScanChallenge
