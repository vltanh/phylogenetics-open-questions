module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace WatermanScan
open scoped BigOperators

def opener (m : ℕ) : ℤ := 4096 * (m : ℤ)^2
def slope (m : ℕ) : ℤ := 64 * (m : ℤ)^2 + 14*m
def shock (m : ℕ) : ℤ := 32 * (m : ℤ)^2
def gap (m d : ℕ) : ℤ :=
  if d=0 then 0 else opener m + slope m*d - (d : ℤ)^2
/-- Position j uses one-based numbering on the right string; the left string is constant. -/
def sub (m j : ℕ) : ℤ :=
  if j < 2*m then 128*(m:ℤ)^2 else if j=2*m then 96*(m:ℤ)^2 else 8192*(m:ℤ)^2
def «prefix» (m h : ℕ) : ℤ :=
  (2*slope m - 28*(m:ℤ))*h - if h=2*m then shock m else 0

/-- Path scores of the full block-gap alignment on the two prefixes. -/
inductive Reach (m : ℕ) : ℕ → ℕ → ℤ → Prop where
  | start : Reach m 0 0 0
  | diagonal {i j : ℕ} {c : ℤ} (p : Reach m i j c) :
      Reach m (i+1) (j+1) (c+sub m (j+1))
  | vertical {i j d : ℕ} {c : ℤ} (p : Reach m i j c) (hd : 0 < d) :
      Reach m (i+d) j (c+gap m d)
  | horizontal {i j d : ℕ} {c : ℤ} (p : Reach m i j c) (hd : 0 < d) :
      Reach m i (j+d) (c+gap m d)
def optimum (m i j : ℕ) : ℤ := sInf {v | Reach m i j v}
def curve (m i h j : ℕ) : ℤ := optimum m i h + gap m (j-h)
def common (m i j : ℕ) : ℤ :=
  2*opener m + slope m*((i:ℤ)+j) - (i:ℤ)^2 - (j:ℤ)^2

/-- An entry records an origin and the first column at which it can be probed. -/
abbrev Saved := List (ℕ × ℕ)
structure Cell where
  winner : ℕ
  probed : List ℕ
  saved : Saved
def step (n j : ℕ) (score : ℕ → ℕ → ℤ) (strict eager : Bool) (pool : Saved) : Cell :=
  let fresh := j-1
  let H := fun h => score h j
  let awake := (pool.filter (fun e => decide (e.2 ≤ j))).map Prod.fst
  let best := awake.foldl (fun a h =>
    if H h < H a ∨ (H h = H a ∧ h < a) then h else a) fresh
  let seen := if eager && decide (H fresh = H best) then pool.map Prod.fst else awake
  let updated := pool.filterMap fun e =>
    if e.1 > best then none
    else if e.1 ∈ seen ∧ H fresh < H e.1 then
      let times := (List.range (n-j)).map (fun d => j+1+d)
      let due := times.find? (fun t => if strict then decide (score e.1 t < score fresh t)
                             else decide (score e.1 t ≤ score fresh t))
      due.map (fun t => (e.1,t))
    else some e
  ⟨best, seen, if best=fresh then (fresh,j+1)::updated else updated⟩
def replay (n : ℕ) (score : ℕ → ℕ → ℤ) (strict eager : Bool) : ℕ → Cell
  | 0 => ⟨0, [], []⟩
  | j+1 => step n (j+1) score strict eager (replay n score strict eager j).saved
def cell (m i : ℕ) (strict eager : Bool) := replay (16*m) (curve m i) strict eager
def rectangle (m : ℕ) (strict : Bool) : ℕ :=
  ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1),
    (cell m (10*m+a) strict false (8*m+b)).probed.length
def early (m : ℕ) (strict : Bool) : ℕ :=
  ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (2*m),
    (cell m (10*m+a) strict true (1+b)).probed.length
end WatermanScan
-- END SHARED DEFINITIONS

namespace WatermanScanChallenge
open WatermanScan
open scoped BigOperators

theorem gap_increments (m d : ℕ) (hm : 0 < m) (hd : 1 ≤ d) (hn : d+1 < 16*m) :
    0 < gap m (d+2) - gap m (d+1) ∧
    gap m (d+2) - gap m (d+1) < gap m (d+1) - gap m d := by sorry

theorem fixed_substitutions (m : ℕ) (hm : 0< m) :
    sub m 1=128*(m:ℤ)^2 ∧ sub m (2*m)=96*(m:ℤ)^2 ∧
    sub m (2*m+1)=8192*(m:ℤ)^2 := by sorry

theorem prefix_paths (m i : ℕ) (hm : 0< m) (lo : 10*m≤ i) (hi : i≤11*m) :
    (∀ h, h≤2*m → optimum m i h=«prefix» m h+gap m (i-h)) ∧
    (∀ j, 2*m< j → j≤9*m →
      IsLeast {c : ℤ | ∃ h : ℕ, h≤2*m ∧ c=«prefix» m h+gap m (i-h)+gap m (j-h)}
        (optimum m i j)) := by sorry

theorem curve_expansion (m i h j : ℕ) (hm : 0< m) (lo : 10*m≤ i) (hi : i≤11*m)
    (small : h≤2*m) (past : h< j) :
    curve m i h j=common m i j+2*(h:ℤ)*((j:ℤ)-(14*m-i))-2*(h:ℤ)^2-
      (if h=2*m then shock m else 0) := by sorry

theorem ordinary_difference (t h l j : ℤ) :
    (2*h*(j-t)-2*h^2)-(2*l*(j-t)-2*l^2)=2*(l-h)*(t+h+l-j) := by sorry

theorem fresh_premium (m d : ℕ) (hd : 0< d) :
    gap m d + gap m 1 - gap m (d+1)=opener m+2*d := by sorry

theorem probe_ceiling (n j : ℕ) (score : ℕ → ℕ → ℤ) (strict eager : Bool) :
    (replay n score strict eager j).probed.length ≤ j-1 := by sorry

theorem lazy_rectangle (m : ℕ) (hm : 0< m) (strict : Bool) :
    (m+1)^2*(2*m-1) ≤ rectangle m strict := by sorry

theorem eager_rectangle (m : ℕ) (hm : 0< m) (strict : Bool) :
    (m+1)*(2*m)*(2*m-1)/2 ≤ early m strict := by sorry

end WatermanScanChallenge
