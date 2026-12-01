module
public import SpineSize
public import TightSpine

@[expose] public section
namespace UniversalHeight.Tight
open LeafGrowth Finset

/-- Sum of the costs at all open dyadic spine positions. -/
private def mass (h : ℕ) (cost : ℕ → ℕ) := sideSum cost 0 (2^h-1)

private theorem mass_split (h : ℕ) (f a b : ℕ → ℕ)
    (hl : ∀ i, i < 2^h → f i = a i) (hr : ∀ i, 2^h < i → f i = b (i-2^h)) :
    mass (h+1) f = mass h a + f (2^h) + mass h b := by
  have pos := Nat.two_pow_pos h
  have cut : 2^(h+1)-1 = (2^h-1+1)+(2^h-1) := by rw [pow_succ]; omega
  unfold mass sideSum
  rw [cut,sum_range_add,sum_range_succ]
  simp only [zero_add,show 2^h-1+1=2^h by omega]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro i hi
    exact hl _ (by have := mem_range.mp hi; omega)
  · apply sum_congr rfl
    intro i _
    rw [hr _ (by omega),show 2^h+i+1-2^h=i+1 by omega]

private theorem raw_pos (h i : ℕ) (lo : 0 < i) (hi : i < 2^h) : 0 < raw h i := by
  induction h generalizing i with
  | zero => simp at hi; omega
  | succ h ih =>
    rw [pow_succ] at hi
    rw [raw]
    split_ifs with l m
    · exact ih _ lo l
    · omega
    · exact ih _ (by omega) (by omega)

private theorem side_pos (h i : ℕ) (lo : 0 < i) (hi : i+1 < 2^h) : 0 < side h i := by
  by_contra! zero
  have ir : 1 ≤ raw h i := raw_pos h i lo (by omega)
  have big := Nat.pow_le_pow_right (n:=2) (by decide) ir
  have eq := capacity h i lo (by omega)
  rw [show side h i=0 by omega, pow_zero] at eq
  omega

private theorem last_side (h : ℕ) : side (h+1) (2^(h+1)-1)=0 := by
  have pos : 1<2^(h+1) := Nat.one_lt_pow (by omega) (by decide)
  have eq := capacity (h+1) (2^(h+1)-1) (by omega) (by omega)
  have one : 2^(side (h+1) (2^(h+1)-1)) ≤ 1 := by
    rw [eq]; exact (min_le_right ..).trans (by omega)
  by_contra! bad
  have big := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 1≤side (h+1) (2^(h+1)-1) by omega)
  omega

private def thin (M : ℕ → ℕ) (k : ℕ) := if k=0 then 0 else M k
private def rawTotal (M : ℕ → ℕ) (h : ℕ) := mass h (fun i => thin M (raw h i))
private def minusTotal (M : ℕ → ℕ) (h : ℕ) := mass h (fun i => thin M (side h i))
private def plusTotal (M P : ℕ → ℕ) (h : ℕ) := mass h (fun i =>
  if side h i < raw h i then P (side h i) else thin M (side h i))

private theorem mass_recurrences (M P : ℕ → ℕ) (h : ℕ) :
    rawTotal M (h+1) = rawTotal M h + M (h+1) + rawTotal M h ∧
    minusTotal M (h+1) = rawTotal M h + thin M h + minusTotal M h ∧
    plusTotal M P (h+1) = rawTotal M h + P h + plusTotal M P h := by
  constructor
  · unfold rawTotal
    refine (mass_split h _ (fun i=>thin M (raw h i)) (fun i=>thin M (raw h i)) ?_ ?_).trans ?_
    · intro i l; simp [raw,l]
    · intro i r; simp [raw,show ¬i < 2^h by omega,show i≠2^h by omega]
    · simp [raw,thin]
  constructor
  · unfold minusTotal rawTotal
    refine (mass_split h _ (fun i=>thin M (raw h i)) (fun i=>thin M (side h i)) ?_ ?_).trans ?_
    · intro i l; simp [side,l]
    · intro i r; simp [side,show ¬i < 2^h by omega,show i≠2^h by omega]
    · simp [side]
  · unfold plusTotal rawTotal
    refine (mass_split h _ (fun i=>thin M (raw h i)) (fun i=>if side h i < raw h i then P (side h i) else thin M (side h i)) ?_ ?_).trans ?_
    · intro i l; simp [side,raw,l]
    · intro i r; simp [side,raw,show ¬i < 2^h by omega,show i≠2^h by omega]
    · simp [side,raw]

/-- Dropping the last position is equivalent to allowing a side of size zero at
that position in the sum over the full spine. -/
private theorem drop_last (M : ℕ → ℕ) (k : ℕ) :
    sideSum (fun i => M (side (k+1) i)) 0 (2^(k+1)-2) = minusTotal M (k+1) := by
  have pos : 1<2^(k+1) := Nat.one_lt_pow (by omega) (by decide)
  unfold minusTotal mass sideSum
  rw [show 2^(k+1)-1=2^(k+1)-2+1 by omega,sum_range_succ]
  simp only [zero_add,show 2^(k+1)-2+1=2^(k+1)-1 by omega,last_side,thin,↓reduceIte,add_zero]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have nn := side_pos (k+1) (i+1) (by omega) (by omega)
  simp [nn.ne']

/-- The full version uses a positive-size side tree at every included slot. -/
private theorem full_slots (M P : ℕ → ℕ) (k : ℕ) :
    sideSum (fun i => if side (k+1) i < raw (k+1) i then P (side (k+1) i) else M (side (k+1) i))
      0 (2^(k+1)-1) = plusTotal M P (k+1) := by
  unfold plusTotal mass sideSum
  apply sum_congr rfl
  intro i hi
  simp only [zero_add]
  by_cases b : side (k+1) (i+1) < raw (k+1) (i+1)
  · simp [b]
  · have := mem_range.mp hi
    have r := raw_pos (k+1) (i+1) (by omega) (by omega)
    simp [b,thin,show side (k+1) (i+1)≠0 by omega]

private theorem size_formula (M P : ℕ → ℕ) (p0 : P 0 = 1)
    (minusMass : ∀ h, M (h+1) = 1+minusTotal M (h+1))
    (plusMass : ∀ h, P (h+1) = 1+plusTotal M P (h+1)) (k : ℕ) :
    6*M (k+1)=4^(k+1)+2 ∧ P (k+1)=M (k+1)+2^k := by
  suffices ∀ h, (6*M (h+1)=4^(h+1)+2 ∧ P (h+1)=M (h+1)+2^h) ∧
      rawTotal M (h+1)+1=2*M (h+1) from (this k).1
  intro h
  induction h with
  | zero =>
    obtain ⟨rawRec,minus,plus⟩ := mass_recurrences M P 0
    have m := minusMass 0
    have p := plusMass 0
    simp [rawTotal,minusTotal,plusTotal,mass,sideSum,thin,p0,raw,side] at rawRec minus plus m p ⊢
    omega
  | succ h ih =>
    obtain ⟨rawRec,minus,plus⟩ := mass_recurrences M P (h+1)
    have m := minusMass (h+1)
    have p := plusMass (h+1)
    have m' := minusMass h
    have p' := plusMass h
    simp only [thin,Nat.succ_ne_zero,ite_false] at minus
    rw [pow_succ (4:ℕ) (h+1),pow_succ (2:ℕ) h]
    omega

/-- Exact number of leaves in the height-constrained hosts at both dyadic endpoints. -/
theorem exact_sizes (k : ℕ) :
    6*leaves (minus (k+1)) = 4^(k+1)+2 ∧
      leaves (plus (k+1)) = leaves (minus (k+1)) + 2^k := by
  apply size_formula (fun h => leaves (minus h)) (fun h => leaves (plus h)) (by simp [plus,host,leaves])
  · intro h
    rw [minus_eq,chain_size]
    exact congrArg (1+·) (drop_last (fun h => leaves (minus h)) h)
  · intro h
    rw [plus_eq,chain_size]
    apply congrArg (1+·)
    rw [←full_slots]
    unfold sideSum
    apply sum_congr rfl
    intro j _
    simp only [zero_add]
    split_ifs with tr
    · rfl
    · rw [le_antisymm (side_le_raw (h+1) (j+1)) (le_of_not_gt tr)]

theorem power_size (k : ℕ) :
    6*leaves (plus (k+1)) = 4^(k+1)+2+3*2^(k+1) := by
  obtain ⟨m,p⟩ := exact_sizes k
  rw [pow_succ (2:ℕ) k]; omega

/-- For every target at the dyadic or preceding scale, clipping leaves the
minimum possible height without increasing the explicit bound on the leaf count. -/
theorem plus_height_width (n k : ℕ) (fits : n+1 ≤ 2^(k+1)) :
    ∃ T, Universal (n+1) T ∧ height T=n ∧ 6*leaves T≤4^(k+1)+2+3*2^(k+1) := by
  have ok : n+1 ≤ limit (k+1) true := fits
  refine ⟨clip n (plus (k+1)),universal (k+1) (n+1) true ok,exact_height (k+1) n true ok,?_⟩
  have := clip_leaves n (plus (k+1)); have := power_size k; omega

theorem minus_height_width (n k : ℕ) (fits : n+1 < 2^(k+1)) :
    ∃ T, Universal (n+1) T ∧ height T=n ∧ 6*leaves T≤4^(k+1)+2 := by
  have ok : n+1 ≤ limit (k+1) false := by change n+1≤2^(k+1)-1; omega
  refine ⟨clip n (minus (k+1)),universal (k+1) (n+1) false ok,exact_height (k+1) n false ok,?_⟩
  have := clip_leaves n (minus (k+1)); have := (exact_sizes k).1; omega

end UniversalHeight.Tight
