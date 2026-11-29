module

public import MaximumWidth.Frontiers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace MaximumWidth

theorem width_le_leaves (t : Binary) (h : ℕ) : width t h≤leaves t := by
  cases h with
  | zero => cases t <;> simpa [width] using Nat.succ_le_of_lt (leaves_pos _)
  | succ h =>
    rw [width_succ]
    have cost := (frontier_bounds t h).2.2
    omega

theorem width_above_height (t : Binary) (h : ℕ) (above : height t<h) : width t h=0 := by
  induction t generalizing h with
  | leaf =>
    cases h with
    | zero => exact False.elim (Nat.not_lt_zero _ above)
    | succ h => rfl
  | fork a b iha ihb =>
    cases h with
    | zero => exact False.elim (Nat.not_lt_zero _ above)
    | succ h =>
      simp only [height, Nat.add_lt_add_iff_right, max_lt_iff] at above
      simp [width, iha h above.1, ihb h above.2]

theorem width_le_peak (t : Binary) (h : ℕ) : width t h≤peak t := by
  by_cases room : h≤height t
  · exact Finset.le_sup (f := width t) (Finset.mem_range.mpr (by omega))
  · rw [width_above_height _ _ (by omega)]
    exact Nat.zero_le _

theorem peak_attained (t : Binary) : ∃ h≤height t, peak t=width t h := by
  obtain ⟨h, hm, hv⟩ := Finset.exists_mem_eq_sup (Finset.range (height t+1))
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩ (width t)
  exact ⟨h,by simpa using hm,hv⟩

theorem peak_le_iff (t : Binary) (y : ℕ) : peak t≤y ↔ ∀ h : ℕ, width t h≤y := by
  constructor
  · exact fun h k => (width_le_peak t k).trans h
  · intro b
    obtain ⟨h,_,wh⟩ := peak_attained t
    rw [wh]
    exact b h

theorem level_bit_cost (k j : ℕ) (positive : 0<j) (room : j≤2^k) :
    levelCost k j = bitCost (j-1)+k+2 := by
  have same : 2^k-1-(j-1)=2^k-j := by omega
  have eq := weight_complement k (j-1) (by omega)
  rw [same] at eq
  have le := weight_bound (j-1)
  unfold levelCost bitCost
  omega

private theorem pow_budget (k : ℕ) (pos : 2≤k) : k+2≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases small : k=1
    · subst k; decide
    · have prior := ih (by omega)
      rw [pow_succ,Nat.mul_two]
      omega

/-- For n≥3 the two levels at and just beyond the largest complete level
    already supply the global optimum. -/
theorem maximum_positive (n : ℕ) (nBig : 3≤n) :
    (∃ t : Binary, leaves t=n ∧ peak t=maximum n) ∧
      ∀ t : Binary, leaves t=n → peak t≤maximum n := by
  let k := Nat.log 2 n
  let base := 2^(k-1)
  let top := 1+greedy k (n-k-2)
  have kpos : 0<k := Nat.log_pos (by decide) (by omega)
  have low : 2^k≤n := Nat.pow_log_le_self 2 (by omega)
  have hi : n<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
  have baseRoute : 2*base=2^k := by
    have e : k-1+1=k := by omega
    dsimp [base]
    rw [Nat.mul_comm,← pow_succ,e]
  have basePos : 0<base := Nat.two_pow_pos _
  have expanded : 2^(k+1)=2*2^k := by rw [pow_succ, Nat.mul_comm]
  have budget : k+2≤n := by
    by_cases first : k=1
    · omega
    · exact (pow_budget k (by omega)).trans low
  have g := greedy_correct k (n-k-2)
  have topPos : 0<top := by dsimp [top]; omega
  have fits : top≤2^k := by dsimp [top]; omega
  have cost : levelCost k top≤n := by
    rw [level_bit_cost _ _ topPos fits]
    have eq : top-1 = greedy k (n-k-2) := by simp [top]
    rw [eq]
    have := g.2.1
    omega
  have exactMax : maximum n=2*max base top := by
    unfold maximum
    rw [ite_eq_right (by omega : ¬n≤1)]
  have global : ∀ t : Binary, leaves t=n → peak t≤maximum n := by
    intro t size
    apply (peak_le_iff t _).mpr
    intro h
    rw [exactMax]
    cases h with
    | zero => simp only [width]; have a := le_max_left base top; omega
    | succ h =>
      rw [width_succ]
      let j := live t h
      change 2*j ≤ 2*max base top
      by_cases small : j≤base
      · have le := le_max_left base top
        omega
      · have jpos : 0<j := by omega
        have original := width_le_leaves t (h+1)
        rw [width_succ,size] at original
        change 2*j≤n at original
        have jfits : j≤2^k := by rw [expanded] at hi; omega
        obtain ⟨atCapacity, inBudget⟩ := (level_feasible n h j jpos).mp
          ⟨t,size,width_succ t h⟩
        have hDepth : k≤h := by
          by_contra! higher
          have p : 2^h≤base :=
            (pow_right_mono₀ (by decide : 1≤(2:ℕ))) (show h≤k-1 by omega)
          omega
        have shift := level_cost_add k j (h-k) jpos jfits
        rw [show k+(h-k)=h by omega] at shift
        have bCost := level_bit_cost k j jpos jfits
        have allowed : bitCost (j-1) ≤ n-k-2 := by omega
        have m := g.2.2 (j-1) (by omega) allowed
        have le := le_max_right base top
        change 1+greedy k (n-k-2) ≤ _ at le
        omega
  refine ⟨?_,global⟩
  by_cases bigger : top≤base
  · have baseCost : levelCost (k-1) base≤n := by
      simp [levelCost,show 2^(k-1)=base from rfl,weight_zero,baseRoute,low]
    obtain ⟨t, size, hw⟩ := (level_feasible n (k-1) base basePos).mpr ⟨le_rfl,baseCost⟩
    have attained := width_le_peak t (k-1+1)
    rw [hw] at attained
    have reverse := global t size
    rw [exactMax, max_eq_left bigger] at reverse ⊢
    exact ⟨t,size,by omega⟩
  · obtain ⟨t, size, hw⟩ := (level_feasible n k top topPos).mpr ⟨fits,cost⟩
    have attained := width_le_peak t (k+1)
    rw [hw] at attained
    have reverse := global t size
    rw [exactMax,max_eq_right (by omega)] at reverse ⊢
    exact ⟨t,size,by omega⟩

/-- The explicit maximum with attainment for every positive leaf order. -/
theorem binary_maximum (n : ℕ) (positive : 0<n) :
    (∃ t : Binary, leaves t=n ∧ peak t=maximum n) ∧
      ∀ t : Binary, leaves t=n → peak t≤maximum n := by
  by_cases large : 3≤n
  · exact maximum_positive n large
  · have two : n=1 ∨ n=2 := by omega
    rcases two with rfl | rfl
    · have mn : maximum 1=1 := by decide +kernel
      refine ⟨⟨.leaf,rfl,by decide +kernel⟩,?_⟩
      intro t size
      obtain rfl := leaves_one t size
      rw [mn]
      apply (peak_le_iff _ _).mpr
      intro h; cases h <;> simp [width]
    · have mn : maximum 2=2 := by decide +kernel
      refine ⟨⟨.fork .leaf .leaf,rfl,by decide +kernel⟩,?_⟩
      intro t size
      rw [mn]
      exact (peak_le_iff _ _).mpr (fun h => (width_le_leaves t h).trans_eq size)

theorem widthCost_strict : StrictMono widthCost := by
  apply strictMono_nat_of_lt_succ
  intro j
  let k := Nat.clog 2 j
  have fits : j≤2^k := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  by_cases extra : j+1≤2^k
  · have same : Nat.clog 2 (j+1)=k :=
      le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr extra)
        (Nat.clog_mono_right 2 (by omega))
    have eq : 2^k-j=(2^k-(j+1))+1 := by omega
    have w : weight (2^k-j)≤weight (2^k-(j+1))+1 := by
      rw [eq,← weight_one]
      exact weight_subadd _ _
    unfold widthCost
    rw [same]
    change levelCost k j<levelCost k (j+1)
    unfold levelCost
    omega
  · have equal : j=2^k := by omega
    have w : levelCost k j=2*j := by
      unfold levelCost
      rw [← equal, Nat.sub_self,weight_zero,Nat.add_zero]
    unfold widthCost
    change levelCost k j<levelCost _ (j+1)
    rw [w]
    unfold levelCost
    omega

end MaximumWidth
