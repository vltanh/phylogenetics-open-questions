module
public import WidthBands
public import AllNSpine

@[expose] public section
namespace UniversalHeight.AllN
open Finset LeafGrowth

private theorem cap_test {j i : ℕ} (hj : j ≠ 0) (hi : i ≠ 0) :
    j ≤ rawCap i ↔ 2^(Nat.log 2 j) ∣ i := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hi]
  have pos := Nat.two_pow_pos (i.factorization 2 + 1)
  unfold rawCap
  constructor
  · intro h
    have := Nat.log_lt_of_lt_pow (b:=2) hj (show j < 2^(i.factorization 2 + 1) by omega)
    omega
  · intro h
    have := Nat.lt_pow_of_log_lt (by decide : 1<2) (show Nat.log 2 j < i.factorization 2 + 1 by omega)
    omega

private theorem cap_pos (i : ℕ) : 1 ≤ rawCap i := by
  have := Nat.two_pow_pos (i.factorization 2)
  unfold rawCap; rw [pow_succ]; omega

private theorem reflected (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range n, f (n+2-(i+1)) = ∑ j ∈ Ico 2 (n+2), f j := by
  apply sum_bij (fun i _ => n+2-(i+1))
  · intro i hi
    have := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i hi j hj eq
    have := mem_range.mp hi; have := mem_range.mp hj; omega
  · intro j hj
    obtain ⟨jl,jh⟩ := mem_Ico.mp hj
    exact ⟨n+1-j,mem_range.mpr (by omega),by omega⟩
  · intros; rfl

/-- The first differences are constant on each dyadic band. -/
theorem count_step (m : ℕ) (hm : 2≤m) : count m=count (m-1)+increment m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨n,rfl⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
    have old := count_succ n
    have new := count_succ (n+1)
    rw [sum_range_succ] at new
    let m := n+2
    let gain := fun j => if 2^(Nat.log 2 j) ∣ m-j then increment j else 0
    have point (i) (hi : i∈range n) :
        count (cap m (i+1)) = count (cap (n+1) (i+1)) + gain (m-(i+1)) := by
      have ir := mem_range.mp hi
      let j := m-(i+1)
      have jl : 2≤j := by dsimp [j,m];omega
      have jh : j<n+2 := by dsimp [j,m];omega
      have oldj : n+1-(i+1)=j-1 := by dsimp [j,m];omega
      have flip : m-j=i+1 := by dsimp [j,m];omega
      have test := cap_test (j:=j) (by omega) (Nat.succ_ne_zero i)
      change count (min (rawCap (i+1)) j) = count (min (rawCap (i+1)) (n+1-(i+1))) + gain j
      dsimp only [gain]; rw [oldj,flip]
      by_cases le : j≤rawCap (i+1)
      · simp only [test.mp le,↓reduceIte,min_eq_right le,min_eq_right (by omega : j-1≤rawCap (i+1))]
        exact ih _ jh jl
      · have no : ¬ 2^(Nat.log 2 j) ∣ i+1 := fun h => le (test.mpr h)
        simp only [no,↓reduceIte,min_eq_left (by omega : rawCap (i+1)≤j),min_eq_left (by omega : rawCap (i+1)≤j-1),Nat.add_zero]
    have all := sum_congr rfl point
    rw [sum_add_distrib,reflected n gain] at all
    have total := band_sum (n+2) (by omega)
    change 1 + ∑ j ∈ Ico 2 (n+2), gain j = increment (n+2) at total
    have last : cap (n+2) (n+1)=1 := by
      unfold cap; rw [show n+2-(n+1)=1 by omega,min_eq_right (cap_pos _)]
    rw [last,count_one] at new
    change count (n+2) = 1 + ((∑ i∈range n, count (cap (n+2) (i+1))) + 1) at new
    change (∑ i∈range n, count (cap (n+2) (i+1))) = _ at all
    change count (n+2) = count (n+1)+increment (n+2)
    omega

private theorem interpolation (h t : ℕ) (within : t ≤ 2^(h+1)) :
    count (2^(h+1)-1+t) = count (2^(h+1)-1)+t*2^h := by
  induction t with
  | zero => simp
  | succ t ih =>
    have pos := Nat.two_pow_pos h
    have top : 2 ≤ 2^(h+1) := by rw [pow_succ];omega
    have high : 2^(h+1)-1+(t+1)<2^((h+1)+1) := by rw [pow_succ (2:ℕ) (h+1)];omega
    have low : 2^(h+1) ≤ 2^(h+1)-1+(t+1) := by omega
    have idx := (Nat.log_eq_iff (b:=2) (Or.inl (Nat.succ_ne_zero h))).mpr ⟨low,high⟩
    have step := count_step (2^(h+1)-1+(t+1)) (by omega)
    rw [show 2^(h+1)-1+(t+1)-1 = 2^(h+1)-1+t by omega,ih (by omega)] at step
    rw [increment,idx,show h.succ-1=h by omega] at step
    rw [Nat.succ_mul]
    omega

theorem endpoint (h : ℕ) : 6*count (2^(h+1)-1) = 4^(h+1)+2 := by
  induction h with
  | zero => change 6*count 1=6; rw [count_one]
  | succ h ih =>
    have bound := interpolation h (2^(h+1)) le_rfl
    have nonzero := Nat.two_pow_pos (h+1)
    rw [show 2^(h+1)-1+2^(h+1)=2^((h+1)+1)-1 by rw [pow_succ (2:ℕ) (h+1)];omega] at bound
    have sq : (2^(h+1))^2 = 4^(h+1) := by rw [←pow_mul,pow_mul'];norm_num
    rw [bound,pow_succ (4:ℕ) (h+1)]
    have term : 6*(2^(h+1)*2^h)=3*4^(h+1) := by rw [←sq,pow_succ (2:ℕ) h];ring
    nlinarith only [ih,term]

/-- The exact width at every order, written without truncated rational division. -/
theorem exact_count (n h : ℕ) (low : 2^(h+1)≤n+1) (high : n+1≤2^((h+1)+1)) :
    6*count n = 4^(h+1)+2 + 6*(n+1-2^(h+1))*2^h := by
  have t := interpolation h (n+1-2^(h+1)) (by rw [pow_succ (2:ℕ) (h+1)] at high;omega)
  have positive := Nat.two_pow_pos (h+1)
  rw [show 2^(h+1)-1+(n+1-2^(h+1))=n by omega] at t
  have e := endpoint h
  rw [t]; nlinarith only [e]

/-- Uniform quadratic envelopes for the explicit height-optimal construction. -/
theorem envelopes (n : ℕ) (hn : 0<n) :
    (n+1)^2+2 ≤ 6*count n ∧ 48*count n ≤ 9*(n+1)^2+16 := by
  have positive : 1≤Nat.log 2 (n+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  let h := Nat.log 2 (n+1)-1
  have hlog : Nat.log 2 (n+1)=h+1 := by dsimp [h];omega
  have low := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have high := Nat.lt_pow_succ_log_self (b:=2) (by decide) (n+1)
  rw [hlog] at low high
  let L := 2^(h+1)
  let D := n+1-L
  have span : D+L = n+1 := Nat.sub_add_cancel low
  have dlo : D ≤ L := by rw [pow_succ] at high; change n+1-L ≤ L; change n+1<L*2 at high;omega
  have result := exact_count n h low high.le
  have sq : L^2=4^(h+1) := by dsimp [L]; rw [←pow_mul,pow_mul'];norm_num
  have size : 6*count n=L^2+2+3*D*L := by
    rw [result,←sq];dsimp only [D,L];ring
  rw [←span]
  have sizeZ : 6*(count n:ℤ)=(L:ℤ)^2+2+3*(D:ℤ)*L := by exact_mod_cast size
  have dloZ : (D:ℤ)≤L := by exact_mod_cast dlo
  constructor
  · have le : ((D:ℤ)+L)^2+2 ≤ 6*(count n:ℤ) := by
      nlinarith only [sizeZ,mul_nonneg (Int.natCast_nonneg D) (sub_nonneg.mpr dloZ)]
    exact_mod_cast le
  · have le : 48*(count n:ℤ) ≤ 9*((D:ℤ)+L)^2+16 := by
      nlinarith only [sizeZ,sq_nonneg ((L:ℤ)-3*(D:ℤ))]
    exact_mod_cast le

theorem height_optimal_construction (n : ℕ) (positive : 0<n) :
    Universal n (host n) ∧ height (host n)=n-1 ∧ 48*leaves (host n)≤9*(n+1)^2+16 :=
  ⟨host_universal n, host_height n, (envelopes n positive).2⟩

end UniversalHeight.AllN
