module

public import MaximumWidth.Digits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
namespace MaximumWidth

/-- Internal vertices at the frontier depth. -/
def live : Binary → ℕ → ℕ
  | .leaf, _ => 0
  | .fork _ _, 0 => 1
  | .fork a b, k+1 => live a k + live b k

/-- Leaves at or above the frontier. -/
def retired : Binary → ℕ → ℕ
  | .leaf, _ => 1
  | .fork _ _, 0 => 0
  | .fork a b, k+1 => retired a k + retired b k

theorem leaves_pos (t : Binary) : 0 < leaves t := by
  induction t <;> simp_all [leaves]

theorem leaves_one (t : Binary) (one : leaves t = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | fork a b =>
    have ha := leaves_pos a
    have hb := leaves_pos b
    rw [leaves] at one
    omega

theorem width_succ (t : Binary) (k : ℕ) : width t (k+1) = 2*live t k := by
  induction k generalizing t with
  | zero => cases t <;> simp [width, live]
  | succ k ih => cases t <;> simp [width, live, ih, Nat.mul_add]

/-- Bounds from the frontier cut. A premature leaf consumes all of its
    virtual descendant slots and each live vertex requires two leaves. -/
theorem frontier_bounds (t : Binary) (k : ℕ) :
    live t k ≤ 2^k ∧ weight (2^k-live t k) ≤ retired t k ∧
      2*live t k+retired t k ≤ leaves t := by
  induction t generalizing k with
  | leaf => simp [live, retired, leaves, weight_power]
  | fork a b ia ib =>
    cases k with
    | zero =>
      have ha := leaves_pos a
      have hb := leaves_pos b
      simp [live, retired, leaves, weight_zero]
      omega
    | succ k =>
      obtain ⟨ca, wa, ea⟩ := ia k
      obtain ⟨cb, wb, eb⟩ := ib k
      rw [show 2^(k+1)=2^k+2^k by rw [pow_succ, Nat.mul_two]]
      simp only [live, retired, leaves]
      have sum : 2^k+2^k-(live a k+live b k) =
          (2^k-live a k)+(2^k-live b k) := by omega
      rw [sum]
      have w := weight_subadd (2^k-live a k) (2^k-live b k)
      omega

def perfect : ℕ → Binary
  | 0 => .leaf
  | k+1 => .fork (perfect k) (perfect k)

theorem perfect_leaves (k : ℕ) : leaves (perfect k) = 2^k := by
  induction k <;> simp_all [perfect, leaves, pow_succ, Nat.mul_two]

theorem perfect_live (k : ℕ) : live (perfect (k+1)) k = 2^k := by
  induction k <;> simp_all [perfect, live, pow_succ, Nat.mul_two]

theorem perfect_retired (k : ℕ) : retired (perfect (k+1)) k = 0 := by
  induction k <;> simp_all [perfect, retired]

/-- Fill the left virtual block first. The unfinished sibling costs one
    shallow leaf, which agrees with the leading binary digit. -/
theorem minimal_frontier (k j : ℕ) (small : j ≤ 2^k) :
    ∃ t : Binary, live t k=j ∧ retired t k=weight (2^k-j) ∧ leaves t=levelCost k j := by
  induction k generalizing j with
  | zero =>
    by_cases z : j=0
    · subst j
      exact ⟨.leaf, rfl, by simp [retired, weight_one],
        by simp [leaves, levelCost, weight_one]⟩
    · have one : j=1 := by norm_num at small; omega
      subst j
      exact ⟨.fork .leaf .leaf, rfl, by simp [retired, weight_zero],
        by simp [leaves, levelCost, weight_zero]⟩
  | succ k ih =>
    by_cases z : j=0
    · subst j
      exact ⟨.leaf, rfl, by simp [retired, weight_power], by simp [leaves, levelCost, weight_power]⟩
    · have cap : 2^(k+1)=2^k+2^k := by rw [pow_succ, Nat.mul_two]
      by_cases half : j ≤ 2^k
      · obtain ⟨a, ja, ra, la⟩ := ih j half
        have holes : 2^(k+1)-j=2^k+(2^k-j) := by omega
        have pos : 2^k-j<2^k := by omega
        have hw : weight (2^(k+1)-j)=weight (2^k-j)+1 := by
          rw [holes, weight_leading _ _ pos]
        refine ⟨.fork a .leaf, by simp [live, ja], ?_, ?_⟩
        · simp [retired, ra, hw]
        · simp [leaves, la, levelCost, hw, Nat.add_assoc]
      · let r := j-2^k
        have hr : r≤2^k := by dsimp [r]; omega
        obtain ⟨b, jb, rb, lb⟩ := ih r hr
        have holes : 2^(k+1)-j=2^k-r := by dsimp [r]; omega
        have span : 2^k+r=j := by dsimp [r]; omega
        refine ⟨.fork (perfect (k+1)) b, ?_, ?_, ?_⟩
        · simp [live, perfect_live, jb, span]
        · simp [retired, perfect_retired, rb, holes]
        · simp only [leaves, perfect_leaves, lb, levelCost, holes]
          omega

/-- One leaf can be split below an active frontier while preserving its
    internal vertices and its count of shallow leaves. -/
theorem pad_once (t : Binary) (k : ℕ) (nonempty : 0<live t k) :
    ∃ s : Binary, leaves s=leaves t+1 ∧ live s k=live t k ∧ retired s k=retired t k := by
  have splitLeaf (u : Binary) : ∃ u' : Binary, leaves u'=leaves u+1 := by
    induction u with
    | leaf => exact ⟨.fork .leaf .leaf,rfl⟩
    | fork a b ha _ =>
      obtain ⟨a',h⟩ := ha
      exact ⟨.fork a' b, by simp [leaves,h,Nat.add_right_comm]⟩
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf => simp [live] at nonempty
    | fork a b =>
      obtain ⟨a', h⟩ := splitLeaf a
      exact ⟨.fork a' b, by simp [leaves,h,Nat.add_right_comm], rfl, rfl⟩
  | succ k ih =>
    cases t with
    | leaf => simp [live] at nonempty
    | fork a b =>
      by_cases ha : 0<live a k
      · obtain ⟨a', size, h, r⟩ := ih a ha
        exact ⟨.fork a' b, by simp [leaves,size,Nat.add_right_comm],
          by simp [live,h], by simp [retired,r]⟩
      · have hb : 0<live b k := by simp only [live] at nonempty; omega
        obtain ⟨b', size, h, r⟩ := ih b hb
        exact ⟨.fork a b', by simp [leaves,size,Nat.add_assoc],
          by simp [live,h], by simp [retired,r]⟩

theorem pad (t : Binary) (k : ℕ) (nonempty : 0<live t k) (extra : ℕ) :
    ∃ s : Binary, leaves s=leaves t+extra ∧ live s k=live t k ∧ retired s k=retired t k := by
  induction extra with
  | zero => exact ⟨t,by simp,rfl,rfl⟩
  | succ extra ih =>
    obtain ⟨s,hs,ls,rs⟩ := ih
    obtain ⟨u,hu,lu,ru⟩ := pad_once s k (by rwa [ls])
    exact ⟨u,by omega,lu.trans ls,ru.trans rs⟩

/-- Exact feasibility at each positive level. -/
theorem level_feasible (n k j : ℕ) (positive : 0<j) :
    (∃ t : Binary, leaves t=n ∧ width t (k+1)=2*j) ↔ j≤2^k ∧ levelCost k j≤n := by
  constructor
  · rintro ⟨t, nl, w⟩
    rw [width_succ] at w
    have eq : live t k=j := by omega
    obtain ⟨bound, missing, sum⟩ := frontier_bounds t k
    rw [eq] at bound missing sum
    exact ⟨bound, by unfold levelCost; omega⟩
  · rintro ⟨small, cost⟩
    obtain ⟨t, jt, _, minsize⟩ := minimal_frontier k j small
    obtain ⟨s, sz, hs, _⟩ := pad t k (by rwa [jt]) (n-levelCost k j)
    exact ⟨s, by omega, by rw [width_succ,hs,jt]⟩

/-- Once the frontier fits, each increase in depth costs one more shallow leaf. -/
theorem level_cost_add (k j extra : ℕ) (positive : 0<j) (within : j≤2^k) :
    levelCost (k+extra) j = levelCost k j+extra := by
  induction extra with
  | zero => simp
  | succ extra ih =>
    have caps : 2^k≤2^(k+extra) :=
      (pow_right_mono₀ (by decide : 1≤(2:ℕ))) (by omega)
    have half : 2^(k+extra)-j<2^(k+extra) := by omega
    have holes : 2^(k+(extra+1))-j=2^(k+extra)+(2^(k+extra)-j) := by
      rw [← Nat.add_assoc, pow_succ, Nat.mul_two]
      omega
    unfold levelCost at ih ⊢
    rw [holes, weight_leading _ _ half]
    omega

theorem width_feasible (n j : ℕ) (positive : 0<j) :
    (∃ t : Binary, ∃ k : ℕ, leaves t=n ∧ width t (k+1)=2*j) ↔ widthCost j≤n := by
  let k₀ := Nat.clog 2 j
  have base : j≤2^k₀ := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  constructor
  · rintro ⟨t,k,hn,hw⟩
    obtain ⟨room, cost⟩ := (level_feasible n k j positive).mp ⟨t,hn,hw⟩
    have le : k₀≤k := (Nat.clog_le_iff_le_pow (by decide)).mpr room
    have eq : k=k₀+(k-k₀) := by omega
    have shift := level_cost_add k₀ j (k-k₀) positive base
    rw [← eq] at shift
    change levelCost k₀ j ≤ n
    omega
  · intro cost
    obtain ⟨t,hn,hw⟩ := (level_feasible n k₀ j positive).mpr ⟨base,cost⟩
    exact ⟨t,k₀,hn,hw⟩

/-- The complete interval of depths supporting a given width within the budget. -/
theorem feasible_depths (n j k : ℕ) (positive : 0<j) :
    (∃ t : Binary, leaves t=n ∧ width t (k+1)=2*j) ↔
    Nat.clog 2 j ≤ k ∧ widthCost j + (k - Nat.clog 2 j) ≤ n := by
  let d := Nat.clog 2 j
  have base : j≤2^d := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  change (∃ t : Binary, leaves t=n ∧ width t (k+1)=2*j) ↔
    d≤k ∧ levelCost d j+(k-d)≤n
  rw [level_feasible _ _ _ positive]
  have mono : (j≤2^k) ↔ d≤k := (Nat.clog_le_iff_le_pow (by decide)).symm
  rw [mono]
  constructor
  · rintro ⟨lo,cost⟩
    have shift := level_cost_add d j (k-d) positive base
    rw [show d+(k-d)=k by omega] at shift
    exact ⟨lo, by simpa [← shift] using cost⟩
  · rintro ⟨lo,cost⟩
    have shift := level_cost_add d j (k-d) positive base
    rw [show d+(k-d)=k by omega] at shift
    exact ⟨lo, by simpa [shift] using cost⟩

end MaximumWidth
