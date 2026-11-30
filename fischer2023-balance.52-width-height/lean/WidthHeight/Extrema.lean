module

public import WidthHeight.Capacity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Nlinarith
import Mathlib.Tactic.NormNum

@[expose] public section
namespace WidthHeight
open MaximumWidth

-- BEGIN SHARED DEFINITIONS
/-- The largest feasible positive frontier order in the height window
2^k < n <= 2^(k+1). The reused greedy algorithm reads k binary positions. -/
def top (k n : ℕ) : ℕ := 1+greedy k (n-k-2)

def binaryRatio (t : Binary) : ℚ := (peak t : ℚ)/(height t : ℚ)

def minimumHeight (n : ℕ) : ℕ := Nat.clog 2 n

def ratioMaximum (n : ℕ) : ℚ :=
  ((2*top (minimumHeight n-1) n : ℕ) : ℚ)/(minimumHeight n : ℚ)
-- END SHARED DEFINITIONS

theorem linear_le_pow (k : ℕ) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_two]; omega

theorem two_pow_strict (a b : ℕ) (lt : a<b) : 2^a<2^b := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    by_cases eq : a=b
    · subst a
      have p := Nat.two_pow_pos b
      rw [pow_succ,Nat.mul_two]
      omega
    · have smaller := ih a (by omega)
      rw [pow_succ,Nat.mul_two]
      omega

theorem width_le_level_capacity (t : Binary) (d : ℕ) : width t d≤2^d := by
  cases d with
  | zero => simp [width]
  | succ d =>
    have bound := (frontier_bounds t d).1
    rw [width_succ,pow_succ,Nat.mul_two]
    omega

theorem top_feasible (k n : ℕ) (lo : 2^k<n) :
    0<top k n ∧ top k n≤2^k ∧ levelCost k (top k n)≤n := by
  have budget : k+2≤n := by have := linear_le_pow k; omega
  have g := greedy_correct k (n-k-2)
  have pos : 0<top k n := by unfold top; omega
  have fits : top k n≤2^k := by unfold top; omega
  refine ⟨pos,fits,?_⟩
  rw [level_bit_cost k (top k n) pos fits]
  have pred : top k n-1=greedy k (n-k-2) := by simp [top]
  rw [pred]
  omega

theorem feasible_le_top (k n j : ℕ) (pos : 0<j) (fits : j≤2^k)
    (budget : levelCost k j≤n) : j≤top k n := by
  have cost := level_bit_cost k j pos fits
  have allowed : bitCost (j-1)≤n-k-2 := by omega
  have best := (greedy_correct k (n-k-2)).2.2 (j-1) (by omega) allowed
  unfold top
  omega

/-- The final-level maximum is at least the capacity of the preceding level. -/
theorem top_large (k n : ℕ) (lo : 2^k<n) : 2^k≤2*top k n := by
  cases k with
  | zero => have p := (top_feasible 0 n lo).1; norm_num; omega
  | succ k =>
    have p := Nat.two_pow_pos k
    have cost : levelCost (k+1) (2^k)=2^(k+1)+1 := by
      have sub : 2^(k+1)-2^k=2^k := by rw [pow_succ,Nat.mul_two]; omega
      rw [levelCost,sub,weight_power,pow_succ,Nat.mul_two]
      omega
    have fits : 2^k≤2^(k+1) := by rw [pow_succ,Nat.mul_two]; omega
    have best := feasible_le_top (k+1) n (2^k) p fits (by rw [cost]; omega)
    rw [pow_succ,Nat.mul_two]
    omega

/-- The upper leaf budget is automatically large enough for the maximizing
frontier. The witness r=n-2^k supplies the necessary comparison. -/
theorem top_has_capacity (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1)) :
    n≤capacity (k+1) k (top k n) := by
  let r := n-2^k
  have pos : 0<r := by dsimp [r]; omega
  have fits : r≤2^k := by dsimp [r]; rw [pow_succ,Nat.mul_two] at hi; omega
  have count : n=2^k+r := by dsimp [r]; omega
  have small := weight_bound (2^k-r)
  have budget : levelCost k r≤n := by unfold levelCost; omega
  have best := feasible_le_top k n r pos fits budget
  simp only [capacity,show k+1-k=1 by omega,pow_one,show 2-1=1 by decide,Nat.one_mul]
  omega

theorem every_width_le_top (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) (d : ℕ) : width t d≤2*top k n := by
  cases d with
  | zero => have p := (top_feasible k n lo).1; simp only [width]; omega
  | succ d =>
    by_cases early : d<k
    · have bound := width_le_level_capacity t (d+1)
      have lowerLevel : 2^(d+1)≤2^k :=
        (pow_right_mono₀ (by decide : 1≤(2:ℕ))) (by omega)
      exact bound.trans (lowerLevel.trans (top_large k n lo))
    · let j := live t d
      rw [width_succ]
      change 2*j≤2*top k n
      by_cases zero : j=0
      · simp [zero]
      · have pos : 0<j := by omega
        have wLeaves := width_le_leaves t (d+1)
        rw [width_succ,nt] at wLeaves
        change 2*j≤n at wLeaves
        have fits : j≤2^k := by rw [pow_succ,Nat.mul_two] at hi; omega
        obtain ⟨_,budget⟩ := (level_feasible n d j pos).mp ⟨t,nt,width_succ t d⟩
        have shift := level_cost_add k j (d-k) pos fits
        rw [show k+(d-k)=d by omega] at shift
        have best := feasible_le_top k n j pos fits (by omega)
        omega

theorem height_lower_in_window (k n : ℕ) (lo : 2^k<n)
    (t : Binary) (nt : leaves t=n) : k+1≤height t := by
  by_contra! smaller
  have upper := leaves_le_capacity_at_height t k (by omega)
  omega

/-- Simultaneous attainment, with a widest level specifically at the
last level. This is stronger than separate extremal-width and height facts. -/
theorem simultaneous_extrema (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1)) :
    (∃ t : Binary, leaves t=n ∧ height t=k+1 ∧
      width t (k+1)=2*top k n ∧ peak t=2*top k n) ∧
    ∀ t : Binary, leaves t=n → peak t≤2*top k n ∧ k+1≤height t := by
  have topData := top_feasible k n lo
  have cap := top_has_capacity k n lo hi
  obtain ⟨t,nt,ht,wt⟩ := (exact_height_frontier n (k+1) k (top k n)
    topData.1 (by omega)).mpr ⟨topData.2.1,by simpa using topData.2.2,cap⟩
  have upper (u : Binary) (nu : leaves u=n) : peak u≤2*top k n :=
    (peak_le_iff u _).mpr (every_width_le_top k n lo hi u nu)
  have lower := width_le_peak t (k+1)
  refine ⟨⟨t,nt,ht,wt,by have := upper t nt; omega⟩,?_⟩
  exact fun u nu => ⟨upper u nu,height_lower_in_window k n lo u nu⟩

theorem ratio_bound_in_window (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) :
    binaryRatio t ≤ ((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) := by
  obtain ⟨pw,hh⟩ := (simultaneous_extrema k n lo hi).2 t nt
  have ht : (0:ℚ)<(height t : ℚ) := by exact_mod_cast (show 0<height t by omega)
  have hk : (0:ℚ)<((k+1 : ℕ) : ℚ) := by positivity
  have p : (peak t : ℚ)≤((2*top k n : ℕ) : ℚ) := by exact_mod_cast pw
  have h : ((k+1 : ℕ) : ℚ)≤(height t : ℚ) := by exact_mod_cast hh
  unfold binaryRatio
  apply (div_le_div_iff₀ ht hk).mpr
  have nonnegative : (0:ℚ)≤((2*top k n : ℕ) : ℚ) := by positivity
  nlinarith

/-- All maximizing trees are exactly those simultaneously realizing the
width maximum and height minimum. -/
theorem ratio_eq_iff (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) :
    binaryRatio t = ((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) ↔
      height t=k+1 ∧ peak t=2*top k n := by
  obtain ⟨pw,hh⟩ := (simultaneous_extrema k n lo hi).2 t nt
  have ht : (0:ℚ)<(height t : ℚ) := by exact_mod_cast (show 0<height t by omega)
  have hk : (0:ℚ)<((k+1 : ℕ) : ℚ) := by positivity
  have pos := (top_feasible k n lo).1
  have hp : (0:ℚ)<((2*top k n : ℕ) : ℚ) := by exact_mod_cast (show 0<2*top k n by omega)
  have p : (peak t : ℚ)≤((2*top k n : ℕ) : ℚ) := by exact_mod_cast pw
  have h : ((k+1 : ℕ) : ℚ)≤(height t : ℚ) := by exact_mod_cast hh
  constructor
  · intro eq
    have cross := (div_eq_div_iff (ne_of_gt ht) (ne_of_gt hk)).mp eq
    have hq : (height t : ℚ)=((k+1 : ℕ) : ℚ) := by nlinarith
    have hn : height t=k+1 := by exact_mod_cast hq
    have pq : (peak t : ℚ)=((2*top k n : ℕ) : ℚ) := by nlinarith
    exact ⟨hn,by exact_mod_cast pq⟩
  · rintro ⟨heightEq,peakEq⟩
    simp [binaryRatio,heightEq,peakEq]

/-- A structural test involving only the last two levels, rather than
enumeration or comparison against other tree shapes. -/
theorem ratio_maximizers_last_levels (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) :
    binaryRatio t = ((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) ↔
      height t=k+1 ∧
        (width t (k+1)=2*top k n ∨ width t k=2*top k n) := by
  rw [ratio_eq_iff k n lo hi t nt]
  constructor
  · rintro ⟨ht,pt⟩
    obtain ⟨d,dh,pd⟩ := peak_attained t
    have large := top_large k n lo
    have cap := width_le_level_capacity t d
    have lower : k≤d := by
      by_contra! early
      have smaller := two_pow_strict d k early
      omega
    refine ⟨ht,?_⟩
    have two : d=k+1 ∨ d=k := by omega
    rcases two with rfl | rfl <;> simp_all
  · rintro ⟨ht,at⟩
    have upper := (simultaneous_extrema k n lo hi).2 t nt
    refine ⟨ht,?_⟩
    rcases at with last | penultimate
    · have lower := width_le_peak t (k+1); omega
    · have lower := width_le_peak t k; omega

theorem penultimate_peak (k n : ℕ) (lo : 2^k<n) (t : Binary)
    (at : width t k=2*top k n) : 2*top k n=2^k := by
  have lower := top_large k n lo
  have upper := width_le_level_capacity t k
  omega

theorem window_is_clog (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1)) :
    minimumHeight n=k+1 := by
  have upper : Nat.clog 2 n≤k+1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hi
  have lower : ¬Nat.clog 2 n≤k := by
    intro small
    have bounded := (Nat.clog_le_iff_le_pow (by decide)).mp small
    omega
  unfold minimumHeight
  omega

theorem clog_window (n : ℕ) (many : 2≤n) :
    2^(minimumHeight n-1)<n ∧ n≤2^((minimumHeight n-1)+1) := by
  have positive : 0<minimumHeight n := by
    by_contra! zero
    have bound : Nat.clog 2 n≤0 := by change minimumHeight n≤0; omega
    have small := (Nat.clog_le_iff_le_pow (by decide)).mp bound
    norm_num at small
    omega
  have suc : minimumHeight n-1+1=minimumHeight n := by omega
  have hi : n≤2^(minimumHeight n) := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  refine ⟨?_,by rwa [suc]⟩
  by_contra! small
  have contradiction := (Nat.clog_le_iff_le_pow (by decide)).mpr small
  change minimumHeight n≤minimumHeight n-1 at contradiction
  omega

/-- The main formula and exact equality characterization, for every n>=2. -/
theorem binary_ratio_maximum (n : ℕ) (many : 2≤n) :
    (∃ t : Binary, leaves t=n ∧ binaryRatio t=ratioMaximum n) ∧
    ∀ t : Binary, leaves t=n →
      binaryRatio t≤ratioMaximum n ∧
      (binaryRatio t=ratioMaximum n ↔
        height t=minimumHeight n ∧ peak t=2*top (minimumHeight n-1) n) := by
  let k := minimumHeight n-1
  obtain ⟨lo,hi⟩ := clog_window n many
  change 2^k<n at lo
  change n≤2^(k+1) at hi
  have heightEq := window_is_clog k n lo hi
  have formula : ratioMaximum n=((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) := by
    unfold ratioMaximum
    change ((2*top k n : ℕ) : ℚ)/(minimumHeight n : ℚ)=_
    rw [heightEq]
  obtain ⟨t,nt,ht,_,pt⟩ := (simultaneous_extrema k n lo hi).1
  refine ⟨⟨t,nt,?_⟩,?_⟩
  · rw [formula]
    exact (ratio_eq_iff k n lo hi t nt).mpr ⟨ht,pt⟩
  · intro u nu
    rw [formula,heightEq]
    exact ⟨ratio_bound_in_window k n lo hi u nu,
      ratio_eq_iff k n lo hi u nu⟩

end WidthHeight
