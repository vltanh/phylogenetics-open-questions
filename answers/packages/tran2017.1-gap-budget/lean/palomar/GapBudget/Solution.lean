import Mathlib

namespace GapBudgetChallenge

def PositiveRuns (a : List ℕ) : Prop := ∀ x ∈ a, 0 < x

/-- Algorithm 9, including its explicit sign(0) = 0 case. -/
def sourceMorph (m n p d : ℕ) : ℕ :=
  if m < n then m + ((n - m + 1) * p) / d
  else if n < m then m - ((m - n + 1) * p) / d
  else m

/-- At r=0 no prefix is merged, but A₁ is still morphed. -/
def mergeCount (k p d : ℕ) : ℕ := max 1 ((k * p + d - 1) / d)

/-- The common-parameter Algorithm 10 described below Algorithm 13. -/
def sourceMerge (a : List ℕ) (n p d : ℕ) : List ℕ :=
  let q := mergeCount a.length p d
  sourceMorph (a.take q).sum n p d :: a.drop q

/-- Algorithm 10 when its two random calls are independent. -/
def sourceMergeIndependent (a : List ℕ) (n pu du pv dv : ℕ) : List ℕ :=
  let q := mergeCount a.length pu du
  sourceMorph (a.take q).sum n pv dv :: a.drop q

/-- The maximizing cut in the equal-total problem, for M ≥ k ≥ 2. -/
def peakCut (m k : ℕ) : ℕ := min (k - 1) ((m + 1) / 2)

def peakExcess (m k : ℕ) : ℕ :=
  let q := peakCut m k
  (q * (m - q + 1)) / k

/-- One long final run, all preceding runs of length one. -/
def extremalRuns (m k : ℕ) : List ℕ :=
  List.replicate (k - 1) 1 ++ [m - (k - 1)]

/-- Quotient/remainder streaming form of cumulative-floor rounding. -/
def quotas (d carry : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (carry + x) / d :: quotas d ((carry + x) % d) xs

def finalCarry (d carry : ℕ) : List ℕ → ℕ
  | [] => carry
  | x :: xs => finalCarry d ((carry + x) % d) xs

/-- The integer numerator at each residue slot. -/
def tokens (p d : ℕ) : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => ((d - p) * a + p * b) :: tokens p d as bs
  | _, _ => []

/-- Replacement for mapping(A,B,p/d), applied to one row's gap-slot counts. -/
def interpolate (a b : List ℕ) (p d : ℕ) : List ℕ :=
  quotas d 0 (tokens p d a b)

def widthBlend (w v p d : ℕ) : ℕ := ((d - p) * w + p * v) / d

/-- Missing slots mean zero. Any terminal extra slots are concatenated.
For valid row encodings there are exactly word.length + 1 slots. -/
def render {α : Type*} : List α → List ℕ → List (Option α)
  | [], gs => List.replicate gs.sum none
  | a :: as, [] => some a :: render as []
  | a :: as, g :: gs => List.replicate g none ++ some a :: render as gs

def ungap {α : Type*} (row : List (Option α)) : List α := row.filterMap id

/-- The three widths in one corrected cognitive/social update. -/
def swarmWidth (w personal global p₁ d₁ p₂ d₂ pc dc : ℕ) : ℕ :=
  widthBlend (widthBlend w personal p₁ d₁)
    (widthBlend w global p₂ d₂) pc dc

/-- All widths obtainable from initial particles by finite corrected mappings.
Selecting an archived state introduces no new width. All three update stages
are applications of the blend constructor. -/
inductive GeneratedWidth (initial : List ℕ) : ℕ → Prop
  | seed (w : ℕ) (hw : w ∈ initial) : GeneratedWidth initial w
  | blend {w v : ℕ} (p d : ℕ) (hd : 0 < d) (hp : p ≤ d)
      (hw : GeneratedWidth initial w) (hv : GeneratedWidth initial v) :
      GeneratedWidth initial (widthBlend w v p d)

def rowChoices {α : Type*} : ℕ → List α → List (List (Option α))
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | w+1, [] => [List.replicate (w+1) none]
  | w+1, x :: xs =>
    (rowChoices w xs).map (List.cons (some x)) ++
    (rowChoices w (x :: xs)).map (List.cons none)

def layouts {α : Type*} (w : ℕ) : List (List α) → List (List (List (Option α)))
  | [] => [[]]
  | x :: xs => (rowChoices w x).flatMap fun r => (layouts w xs).map (List.cons r)

def sweep {α : Type*} (cap : ℕ) (xs : List (List α)) :=
  (List.range (cap+1)).flatMap fun w => (layouts w xs).map (Prod.mk w)

def admissible {α : Type*} (cap : ℕ) (xs : List (List α))
    (z : ℕ × List (List (Option α))) : Prop :=
  z.1 ≤ cap ∧ z.2.map ungap = xs ∧ ∀ r ∈ z.2, r.length = z.1

def best {β : Type*} {S : Type*} [LinearOrder S] (f : β → S) (b : β) : List β → β
  | [] => b
  | x :: xs => best f (if f b < f x then x else b) xs

theorem division_bounds (a d : ℕ) (hd : 0 < d) :
    (a / d) * d ≤ a ∧ a < (a / d + 1) * d := by
  have h := Nat.div_add_mod a d
  have hr := Nat.mod_lt a hd
  rw [Nat.mul_comm d] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem quotient_unique (a q r d : ℕ) (hd : 0 < d)
    (h : a = q * d + r) (hr : r < d) : a / d = q := by
  obtain ⟨hl, hu⟩ := division_bounds a d hd
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hm := Nat.mul_le_mul_right d (show a / d + 1 ≤ q by omega)
    nlinarith
  · have hm := Nat.mul_le_mul_right d (show q + 1 ≤ a / d by omega)
    nlinarith

theorem divide_multiple (d n : ℕ) (hd : 0 < d) : (d * n) / d = n := by
  exact quotient_unique (d * n) n 0 d hd (by ring) hd

theorem multiple_mod (d n : ℕ) (hd : 0 < d) : (d * n) % d = 0 := by
  have h := Nat.div_add_mod (d * n) d
  rw [divide_multiple d n hd] at h
  omega

theorem divide_shift (a d t : ℕ) (hd : 0 < d) :
    (d * t + a) / d = t + a / d := by
  apply quotient_unique (d * t + a) (t + a / d) (a % d) d hd
  · have h := Nat.div_add_mod a d
    nlinarith
  · exact Nat.mod_lt a hd

theorem division_cross_bound (x y k d : ℕ) (hk : 0 < k) (hd : 0 < d)
    (h : k * x ≤ d * y) : x / d ≤ y / k := by
  have hx := (division_bounds x d hd).1
  have hm := Nat.mul_le_mul_left k hx
  have hxy : (x / d) * k ≤ y := by
    by_contra hno
    have hh := Nat.mul_le_mul_right d (show y + 1 ≤ (x / d) * k by omega)
    nlinarith
  exact (Nat.le_div_iff_mul_le hk).2 hxy

theorem positive_sum_length (a : List ℕ) (ha : PositiveRuns a) : a.length ≤ a.sum := by
  revert ha
  induction a with
  | nil => intro ha; simp
  | cons x xs ih =>
    intro ha
    have hx : 0 < x := ha x (by simp)
    have hs : PositiveRuns xs := by
      intro y hy
      exact ha y (by simp [hy])
    have h := ih hs
    simp only [List.length_cons, List.sum_cons]
    omega

theorem sum_split (a : List ℕ) (q : ℕ) :
    (a.take q).sum + (a.drop q).sum = a.sum := by
  simpa only [List.sum_append] using congrArg List.sum (List.take_append_drop q a)

theorem prefix_lower (a : List ℕ) (ha : PositiveRuns a) (q : ℕ)
    (hq : q ≤ a.length) : q ≤ (a.take q).sum := by
  have hp : PositiveRuns (a.take q) := by
    intro x hx
    exact ha x (List.mem_of_mem_take hx)
  have h := positive_sum_length (a.take q) hp
  simpa only [List.length_take, Nat.min_eq_left hq] using h

-- BEGIN TARGET merge_count_bounds
theorem merge_count_bounds (k p d : ℕ) (hk : 0 < k) (hd : 0 < d)
    (hp : p ≤ d) :
    1 ≤ mergeCount k p d ∧ mergeCount k p d ≤ k ∧
      k * p ≤ mergeCount k p d * d := by
  let z := k * p + d - 1
  obtain ⟨hl, hu⟩ := division_bounds z d hd
  have hz : z + 1 = k * p + d := by dsimp [z]; omega
  have hp' := Nat.mul_le_mul_left k hp
  have hraw : z / d ≤ k := by
    by_contra hh
    have hm := Nat.mul_le_mul_right d (show k + 1 ≤ z / d by omega)
    nlinarith
  have hkp : k * p ≤ (z / d) * d := by nlinarith
  have hmax : z / d ≤ max 1 (z / d) := le_max_right _ _
  have hmul := Nat.mul_le_mul_right d hmax
  change 1 ≤ max 1 (z / d) ∧ max 1 (z / d) ≤ k ∧ k * p ≤ max 1 (z / d) * d
  exact ⟨le_max_left _ _, max_le (by omega) hraw, by omega⟩
-- END TARGET merge_count_bounds

theorem merge_count_grid (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    mergeCount k q k = q := by
  have hdiv : (k * q + k - 1) / k = q := by
    apply quotient_unique (k * q + k - 1) q (k - 1) k hk
    · have hh : k * q + k - 1 = k * q + (k - 1) := by omega
      rw [hh]
      ring
    · omega
  simp only [mergeCount, hdiv]
  exact max_eq_right (by omega)

theorem morph_up (m n p d : ℕ) (hm : m ≤ n) (hp : p < d) :
    sourceMorph m n p d = m + ((n - m + 1) * p) / d := by
  by_cases h : m < n
  · simp [sourceMorph, h]
  · have he : m = n := by omega
    subst n
    simp [sourceMorph, Nat.div_eq_of_lt hp]

-- BEGIN TARGET source_morph_interval
theorem source_morph_interval (m n p d : ℕ) (hp : p < d) :
    min m n ≤ sourceMorph m n p d ∧ sourceMorph m n p d ≤ max m n := by
  have hd : 0 < d := by omega
  by_cases hup : m < n
  · have hm : 0 < n - m + 1 := by omega
    have hb : ((n - m + 1) * p) / d < n - m + 1 :=
      (Nat.div_lt_iff_lt_mul hd).2 (Nat.mul_lt_mul_of_pos_left hp hm)
    simp only [sourceMorph, hup, ite_true, min_eq_left (by omega : m ≤ n),
      max_eq_right (by omega : m ≤ n)]
    generalize ((n - m + 1) * p) / d = q at hb ⊢
    omega
  · by_cases hdown : n < m
    · have hm : 0 < m - n + 1 := by omega
      have hb : ((m - n + 1) * p) / d < m - n + 1 :=
        (Nat.div_lt_iff_lt_mul hd).2 (Nat.mul_lt_mul_of_pos_left hp hm)
      simp only [sourceMorph, hup, ite_false, hdown, ite_true,
        min_eq_right (by omega : n ≤ m), max_eq_left (by omega : n ≤ m)]
      generalize ((m - n + 1) * p) / d = q at hb ⊢
      omega
    · have he : m = n := by omega
      subst n
      simp [sourceMorph]
-- END TARGET source_morph_interval

-- BEGIN TARGET source_equal_total
theorem source_equal_total (a : List ℕ) (p d : ℕ) (hp : p < d) :
    (sourceMerge a a.sum p d).sum = a.sum +
      ((a.sum - (a.take (mergeCount a.length p d)).sum + 1) * p) / d := by
  have hs := sum_split a (mergeCount a.length p d)
  have hh : (a.take (mergeCount a.length p d)).sum ≤ a.sum := by omega
  simp only [sourceMerge, List.sum_cons]
  rw [morph_up _ _ _ _ hh hp]
  omega
-- END TARGET source_equal_total

-- BEGIN TARGET literal_inflation
theorem literal_inflation :
    sourceMerge [1, 7] 8 1 2 = [5, 7] ∧
    (sourceMerge [1, 7] 8 1 2).sum = 12 := by
  norm_num [sourceMerge, mergeCount, sourceMorph]
-- END TARGET literal_inflation

theorem concave_order (c a q : ℤ) (h : q ≤ a) (hs : a + q ≤ c) :
    q * (c - q) ≤ a * (c - a) := by
  have hp := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs)
  nlinarith

theorem peak_bounds (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) :
    1 ≤ peakCut m k ∧ peakCut m k < k ∧ 2 * peakCut m k ≤ m + 1 := by
  dsimp [peakCut]
  omega

-- BEGIN TARGET quadratic_peak
theorem quadratic_peak (m k q : ℕ) (hk : 2 ≤ k) (hm : k ≤ m)
    (hq : q < k) :
    q * (m - q + 1) ≤ peakCut m k * (m - peakCut m k + 1) := by
  let a := peakCut m k
  have ha := peak_bounds m k hk hm
  have hqm : q ≤ m := by omega
  have ham : a ≤ m := by dsimp [a]; omega
  have heq : ((m - q + 1 : ℕ) : ℤ) = (m : ℤ) + 1 - q := by omega
  have hea : ((m - a + 1 : ℕ) : ℤ) = (m : ℤ) + 1 - a := by omega
  have hc : (q : ℤ) * ((m : ℤ) + 1 - q) ≤
      (a : ℤ) * ((m : ℤ) + 1 - a) := by
    by_cases hqa : q ≤ a
    · apply concave_order
      · omega
      · dsimp [a] at *
        omega
    · have hac : a = (m + 1) / 2 := by
        dsimp [a, peakCut] at *
        omega
      have hp := mul_nonneg
        (show (0 : ℤ) ≤ (q : ℤ) - a by omega)
        (show (0 : ℤ) ≤ (q : ℤ) + a - ((m : ℤ) + 1) by omega)
      nlinarith
  have hn : (q : ℤ) * ((m - q + 1 : ℕ) : ℤ) ≤
      (a : ℤ) * ((m - a + 1 : ℕ) : ℤ) := by
    simpa only [heq, hea] using hc
  exact_mod_cast hn
-- END TARGET quadratic_peak

theorem source_cut_bound (a : List ℕ) (ha : PositiveRuns a)
    (hk : 0 < a.length) (p d : ℕ) (hp : p < d)
    :
    ((a.sum - (a.take (mergeCount a.length p d)).sum + 1) * p) / d ≤
      (mergeCount a.length p d * (a.sum - mergeCount a.length p d + 1)) / a.length := by
  let q := mergeCount a.length p d
  let s := (a.take q).sum
  have hd : 0 < d := by omega
  obtain ⟨hq1, hqk, hkp⟩ := merge_count_bounds a.length p d hk hd (by omega)
  have hqs : q ≤ s := prefix_lower a ha q hqk
  have hs : s ≤ a.sum := by have h := sum_split a q; omega
  have hn : a.sum - s + 1 ≤ a.sum - q + 1 := by omega
  have hm := Nat.mul_le_mul hkp hn
  apply division_cross_bound _ _ _ _ hk hd
  dsimp [q, s] at *
  nlinarith [hm]

-- BEGIN TARGET source_sharp_upper
theorem source_sharp_upper (a : List ℕ) (ha : PositiveRuns a)
    (hk : 2 ≤ a.length) (p d : ℕ) (hp : p < d) :
    (sourceMerge a a.sum p d).sum ≤ a.sum + peakExcess a.sum a.length := by
  have hm : a.length ≤ a.sum := positive_sum_length a ha
  have hd : 0 < d := by omega
  have hqb := merge_count_bounds a.length p d (by omega) hd (by omega)
  by_cases hq : mergeCount a.length p d = a.length
  · simp [sourceMerge, hq, sourceMorph, peakExcess]
  · have hql : mergeCount a.length p d < a.length := by omega
    have hc := source_cut_bound a ha (by omega) p d hp
    have hpeak := quadratic_peak a.sum a.length (mergeCount a.length p d) hk hm hql
    have hdiv :
        (mergeCount a.length p d * (a.sum - mergeCount a.length p d + 1)) / a.length ≤
        (peakCut a.sum a.length * (a.sum - peakCut a.sum a.length + 1)) / a.length :=
      Nat.div_le_div_right hpeak
    rw [source_equal_total a p d hp]
    dsimp [peakExcess]
    omega
-- END TARGET source_sharp_upper

theorem extremal_shape (m k : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    PositiveRuns (extremalRuns m k) ∧
      (extremalRuns m k).length = k ∧ (extremalRuns m k).sum = m := by
  have ht : 0 < m - (k - 1) := by omega
  constructor
  · intro x hx
    simp only [extremalRuns, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with hleft | hright
    · omega
    · omega
  · simp only [extremalRuns, List.length_append, List.length_replicate,
      List.length_singleton, List.sum_append, List.sum_replicate, List.sum_cons,
      List.sum_nil, smul_eq_mul, Nat.mul_one, Nat.add_zero]
    omega

theorem extremal_prefix (m k q : ℕ) (hq : q < k) :
    ((extremalRuns m k).take q).sum = q := by
  have hq' : q ≤ k - 1 := by omega
  simp [extremalRuns, List.take_append, List.take_replicate,
    Nat.min_eq_left hq', Nat.sub_eq_zero_of_le hq']

-- BEGIN TARGET source_sharp_attainment
theorem source_sharp_attainment (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) :
    PositiveRuns (extremalRuns m k) ∧
    (extremalRuns m k).length = k ∧
    (extremalRuns m k).sum = m ∧
    (sourceMerge (extremalRuns m k) m (peakCut m k) k).sum = m + peakExcess m k := by
  obtain ⟨hpos, hlen, hsum⟩ := extremal_shape m k (by omega) hm
  obtain ⟨hqa, hqk, hqb⟩ := peak_bounds m k hk hm
  refine ⟨hpos, hlen, hsum, ?_⟩
  have h := source_equal_total (extremalRuns m k) (peakCut m k) k hqk
  rw [hlen, hsum, merge_count_grid k (peakCut m k) (by omega) (by omega),
    extremal_prefix m k (peakCut m k) hqk] at h
  simpa only [peakExcess, Nat.mul_comm] using h
-- END TARGET source_sharp_attainment

-- BEGIN TARGET fixed_run_ratio_bound
theorem fixed_run_ratio_bound (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) :
    k * (m + peakExcess m k) ≤ (2 * k - 1) * m := by
  let q := peakCut m k
  obtain ⟨hq1, hqk, hqc⟩ := peak_bounds m k hk hm
  have hd := (division_bounds (q * (m - q + 1)) k (by omega)).1
  have hp : m - q + 1 ≤ m := by dsimp [q]; omega
  have hprod := Nat.mul_le_mul (show q ≤ k - 1 by dsimp [q]; omega) hp
  have he : 2 * k - 1 = k + (k - 1) := by omega
  have hle : k * peakExcess m k ≤ (k - 1) * m := by
    simpa only [peakExcess, q, Nat.mul_comm] using hd.trans hprod
  rw [he, Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_left hle _
-- END TARGET fixed_run_ratio_bound

-- BEGIN TARGET one_run_unchanged
theorem one_run_unchanged (m p d : ℕ) (hp : p < d) :
    sourceMerge [m] m p d = [m] := by
  have hq := merge_count_bounds 1 p d (by omega) (by omega) (by omega)
  have he : mergeCount 1 p d = 1 := by omega
  simp [sourceMerge, he, sourceMorph]
-- END TARGET one_run_unchanged

-- BEGIN TARGET independent_draw_bound
theorem independent_draw_bound (a : List ℕ) (ha : PositiveRuns a)
    (hk : 0 < a.length) (pu du pv dv : ℕ) (hdu : 0 < du)
    (hpu : pu ≤ du) (hpv : pv < dv) :
    (sourceMergeIndependent a a.sum pu du pv dv).sum ≤ 2 * a.sum - 1 := by
  obtain ⟨hq1, hqk, hqp⟩ := merge_count_bounds a.length pu du hk hdu hpu
  have hpre := prefix_lower a ha (mergeCount a.length pu du) hqk
  have hs := sum_split a (mergeCount a.length pu du)
  have hm := source_morph_interval (a.take (mergeCount a.length pu du)).sum
    a.sum pv dv hpv
  have hmax : max (a.take (mergeCount a.length pu du)).sum a.sum = a.sum := by
    apply max_eq_right
    omega
  rw [hmax] at hm
  simp only [sourceMergeIndependent, List.sum_cons]
  omega
-- END TARGET independent_draw_bound

-- BEGIN TARGET independent_draw_attainment
theorem independent_draw_attainment (m k : ℕ) (hk : 2 ≤ k) (hm : k ≤ m) :
    (sourceMergeIndependent (extremalRuns m k) m 0 1 (m - 1) m).sum = 2 * m - 1 := by
  obtain ⟨hpos, hlen, hsum⟩ := extremal_shape m k (by omega) hm
  have hq : mergeCount (extremalRuns m k).length 0 1 = 1 := by
    simp [mergeCount]
  have hs := sum_split (extremalRuns m k) 1
  rw [hsum, extremal_prefix m k 1 (by omega)] at hs
  have hd : 0 < m := by omega
  have hnm : 1 < m := by omega
  have he : m - 1 + 1 = m := by omega
  simp only [sourceMergeIndependent, hq, List.sum_cons,
    extremal_prefix m k 1 (by omega), sourceMorph, hnm, ite_true, he]
  rw [divide_multiple m (m - 1) hd]
  omega
-- END TARGET independent_draw_attainment

theorem quota_length (d carry : ℕ) (xs : List ℕ) :
    (quotas d carry xs).length = xs.length := by
  induction xs generalizing carry with
  | nil => rfl
  | cons x xs ih => simp [quotas, ih]

theorem quota_conservation (d carry : ℕ) (xs : List ℕ) :
    d * (quotas d carry xs).sum + finalCarry d carry xs = carry + xs.sum := by
  induction xs generalizing carry with
  | nil => simp [quotas, finalCarry]
  | cons x xs ih =>
    have hi := ih ((carry + x) % d)
    have he := Nat.div_add_mod (carry + x) d
    simp only [quotas, finalCarry, List.sum_cons]
    nlinarith

theorem carry_bound (d carry : ℕ) (xs : List ℕ) (hd : 0 < d)
    (hc : carry < d) : finalCarry d carry xs < d := by
  induction xs generalizing carry with
  | nil => exact hc
  | cons x xs ih =>
    exact ih ((carry + x) % d) (Nat.mod_lt _ hd)

-- BEGIN TARGET quota_total
theorem quota_total (d carry : ℕ) (xs : List ℕ) (hd : 0 < d)
    (hc : carry < d) : (quotas d carry xs).sum = (carry + xs.sum) / d := by
  have h := quota_conservation d carry xs
  have hr := carry_bound d carry xs hd hc
  symm
  apply quotient_unique (carry + xs.sum) (quotas d carry xs).sum
    (finalCarry d carry xs) d hd
  · nlinarith
  · exact hr
-- END TARGET quota_total

theorem quota_prefix (d carry : ℕ) (xs : List ℕ) (k : ℕ) :
    (quotas d carry xs).take k = quotas d carry (xs.take k) := by
  induction k generalizing carry xs with
  | zero => simp [quotas]
  | succ k ih =>
    cases xs with
    | nil => simp [quotas]
    | cons x xs => simp [quotas, ih]

theorem quota_scaled (d : ℕ) (xs : List ℕ) (hd : 0 < d) :
    quotas d 0 (xs.map (fun x => d * x)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, quotas, Nat.zero_add]
    rw [divide_multiple d x hd, multiple_mod d x hd, ih]

theorem tokens_length (p d : ℕ) (a b : List ℕ) (hlen : a.length = b.length) :
    (tokens p d a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [tokens]
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      simp [tokens, ih ys ht]

theorem tokens_total (p d : ℕ) (a b : List ℕ) (hlen : a.length = b.length) :
    (tokens p d a b).sum = (d - p) * a.sum + p * b.sum := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [tokens]
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      simp only [tokens, List.sum_cons, ih ys ht]
      ring

theorem tokens_prefix (p d : ℕ) (a b : List ℕ) (k : ℕ) :
    (tokens p d a b).take k = tokens p d (a.take k) (b.take k) := by
  induction k generalizing a b with
  | zero => simp [tokens]
  | succ k ih => cases a <;> cases b <;> simp [tokens, ih]

-- BEGIN TARGET interpolate_length
theorem interpolate_length (a b : List ℕ) (p d : ℕ) (hlen : a.length = b.length) :
    (interpolate a b p d).length = a.length := by
  rw [interpolate, quota_length, tokens_length p d a b hlen]
-- END TARGET interpolate_length

-- BEGIN TARGET interpolate_total
theorem interpolate_total (a b : List ℕ) (p d : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    (interpolate a b p d).sum = ((d - p) * a.sum + p * b.sum) / d := by
  rw [interpolate, quota_total d 0 _ hd hd, Nat.zero_add,
    tokens_total p d a b hlen]
-- END TARGET interpolate_total

-- BEGIN TARGET interpolate_prefix
theorem interpolate_prefix (a b : List ℕ) (p d k : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    ((interpolate a b p d).take k).sum =
      ((d - p) * (a.take k).sum + p * (b.take k).sum) / d := by
  have ht : (a.take k).length = (b.take k).length := by simp [hlen]
  rw [interpolate, quota_prefix, tokens_prefix, quota_total d 0 _ hd hd,
    Nat.zero_add, tokens_total p d (a.take k) (b.take k) ht]
-- END TARGET interpolate_prefix

-- BEGIN TARGET prefix_discrepancy
theorem prefix_discrepancy (a b : List ℕ) (p d k : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    ((interpolate a b p d).take k).sum * d ≤
      (d - p) * (a.take k).sum + p * (b.take k).sum ∧
    (d - p) * (a.take k).sum + p * (b.take k).sum <
      (((interpolate a b p d).take k).sum + 1) * d := by
  rw [interpolate_prefix a b p d k hd hlen]
  exact division_bounds _ d hd
-- END TARGET prefix_discrepancy

theorem tokens_left (a b : List ℕ) (d : ℕ) (hlen : a.length = b.length) :
    tokens 0 d a b = a.map (fun x => d * x) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [tokens]
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      simp [tokens, ih ys ht]

theorem tokens_right (a b : List ℕ) (d : ℕ) (hlen : a.length = b.length) :
    tokens d d a b = b.map (fun x => d * x) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [tokens]
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      simp [tokens, ih ys ht]

theorem tokens_identity (a : List ℕ) (p d : ℕ) (hp : p ≤ d) :
    tokens p d a a = a.map (fun x => d * x) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hdp : d - p + p = d := Nat.sub_add_cancel hp
    have he : (d - p) * x + p * x = d * x := by rw [← Nat.add_mul, hdp]
    simp [tokens, he, ih]

-- BEGIN TARGET interpolate_endpoints
theorem interpolate_endpoints (a b : List ℕ) (d : ℕ) (hd : 0 < d)
    (hlen : a.length = b.length) :
    interpolate a b 0 d = a ∧ interpolate a b d d = b := by
  constructor
  · rw [interpolate, tokens_left a b d hlen, quota_scaled d a hd]
  · rw [interpolate, tokens_right a b d hlen, quota_scaled d b hd]
-- END TARGET interpolate_endpoints

-- BEGIN TARGET interpolate_identity
theorem interpolate_identity (a : List ℕ) (p d : ℕ) (hd : 0 < d)
    (hp : p ≤ d) : interpolate a a p d = a := by
  rw [interpolate, tokens_identity a p d hp, quota_scaled d a hd]
-- END TARGET interpolate_identity

theorem token_zero_at (a b : List ℕ) (p d i : ℕ)
    (ha : a[i]? = some 0) (hb : b[i]? = some 0) :
    (tokens p d a b)[i]? = some 0 := by
  induction i generalizing a b with
  | zero => cases a <;> cases b <;> simp_all [tokens]
  | succ i ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simpa [tokens] using ih xs ys (by simpa using ha) (by simpa using hb)

theorem quota_zero_at (xs : List ℕ) (d carry i : ℕ) (hd : 0 < d)
    (hc : carry < d) (hz : xs[i]? = some 0) :
    (quotas d carry xs)[i]? = some 0 := by
  induction i generalizing carry xs with
  | zero =>
    cases xs with
    | nil => simp at hz
    | cons x xs =>
      have hx : x = 0 := by simpa using hz
      simp [quotas, hx, Nat.div_eq_of_lt hc]
  | succ i ih =>
    cases xs with
    | nil => simp at hz
    | cons x xs =>
      simpa [quotas] using ih (xs := xs) (carry := (carry + x) % d)
        (Nat.mod_lt _ hd) (by simpa using hz)

-- BEGIN TARGET interpolate_no_new_slots
theorem interpolate_no_new_slots (a b : List ℕ) (p d i : ℕ) (hd : 0 < d)
    (ha : a[i]? = some 0) (hb : b[i]? = some 0) :
    (interpolate a b p d)[i]? = some 0 := by
  exact quota_zero_at (tokens p d a b) d 0 i hd hd (token_zero_at a b p d i ha hb)
-- END TARGET interpolate_no_new_slots

-- BEGIN TARGET width_interval
theorem width_interval (w v p d : ℕ) (hd : 0 < d) (hp : p ≤ d) :
    min w v ≤ widthBlend w v p d ∧ widthBlend w v p d ≤ max w v := by
  let z := (d - p) * w + p * v
  have hdp : d - p + p = d := Nat.sub_add_cancel hp
  have hl₁ := Nat.mul_le_mul_left (d - p) (min_le_left w v)
  have hl₂ := Nat.mul_le_mul_left p (min_le_right w v)
  have hu₁ := Nat.mul_le_mul_left (d - p) (le_max_left w v)
  have hu₂ := Nat.mul_le_mul_left p (le_max_right w v)
  have hlo : min w v * d ≤ z := by
    have h := Nat.add_le_add hl₁ hl₂
    rw [← Nat.add_mul, hdp, Nat.mul_comm d] at h
    exact h
  have hhi : z ≤ max w v * d := by
    have h := Nat.add_le_add hu₁ hu₂
    rw [← Nat.add_mul, hdp, Nat.mul_comm d] at h
    exact h
  have hmin : min w v ≤ z / d := (Nat.le_div_iff_mul_le hd).2 hlo
  have hmax : z / d ≤ max w v := by
    have h := (division_bounds z d hd).1
    by_contra hn
    have hm := Nat.mul_le_mul_right d (show max w v + 1 ≤ z / d by omega)
    nlinarith
  exact ⟨hmin, hmax⟩
-- END TARGET width_interval

-- BEGIN TARGET common_width_identity
theorem common_width_identity (w v ell p d : ℕ) (hd : 0 < d) (hp : p ≤ d)
    (hw : ell ≤ w) (hv : ell ≤ v) :
    ell + widthBlend (w - ell) (v - ell) p d = widthBlend w v p d := by
  have hew : w - ell + ell = w := Nat.sub_add_cancel hw
  have hev : v - ell + ell = v := Nat.sub_add_cancel hv
  have hdp : d - p + p = d := Nat.sub_add_cancel hp
  have he : (d - p) * w + p * v =
      d * ell + ((d - p) * (w - ell) + p * (v - ell)) := by
    calc
      (d - p) * w + p * v =
          (d - p) * ((w - ell) + ell) + p * ((v - ell) + ell) := by
            rw [hew, hev]
      _ = (d - p + p) * ell + ((d - p) * (w - ell) + p * (v - ell)) := by ring
      _ = d * ell + ((d - p) * (w - ell) + p * (v - ell)) := by rw [hdp]
  unfold widthBlend
  rw [he, divide_shift _ d ell hd]
-- END TARGET common_width_identity

-- BEGIN TARGET render_ungap
theorem render_ungap {α : Type*} (word : List α) (gaps : List ℕ) :
    ungap (render word gaps) = word := by
  induction word generalizing gaps with
  | nil => simp [render, ungap]
  | cons x xs ih =>
    cases gaps with
    | nil => simpa [render, ungap] using congrArg (List.cons x) (ih [])
    | cons g gs => simpa [render, ungap] using congrArg (List.cons x) (ih gs)
-- END TARGET render_ungap

-- BEGIN TARGET render_length
theorem render_length {α : Type*} (word : List α) (gaps : List ℕ) :
    (render word gaps).length = word.length + gaps.sum := by
  induction word generalizing gaps with
  | nil => simp [render]
  | cons x xs ih =>
    cases gaps with
    | nil => simp [render, ih]
    | cons g gs => simp [render, ih]; omega
-- END TARGET render_length

-- BEGIN TARGET alignment_row_width
theorem alignment_row_width {α : Type*} (word : List α) (a b : List ℕ)
    (w v p d : ℕ) (hd : 0 < d) (hp : p ≤ d)
    (hlen : a.length = b.length)
    (ha : word.length + a.sum = w) (hb : word.length + b.sum = v) :
    (render word (interpolate a b p d)).length = widthBlend w v p d := by
  rw [render_length, interpolate_total a b p d hd hlen]
  have haw : a.sum = w - word.length := by omega
  have hbv : b.sum = v - word.length := by omega
  rw [haw, hbv]
  exact common_width_identity w v word.length p d hd hp (by omega) (by omega)
-- END TARGET alignment_row_width

-- BEGIN TARGET swarm_width_bound
theorem swarm_width_bound (w personal global cap p₁ d₁ p₂ d₂ pc dc : ℕ)
    (hd₁ : 0 < d₁) (hp₁ : p₁ ≤ d₁) (hd₂ : 0 < d₂) (hp₂ : p₂ ≤ d₂)
    (hdc : 0 < dc) (hpc : pc ≤ dc)
    (hw : w ≤ cap) (hpersonal : personal ≤ cap) (hglobal : global ≤ cap) :
    swarmWidth w personal global p₁ d₁ p₂ d₂ pc dc ≤ cap := by
  have h₁ := (width_interval w personal p₁ d₁ hd₁ hp₁).2
  have h₂ := (width_interval w global p₂ d₂ hd₂ hp₂).2
  have hc := (width_interval (widthBlend w personal p₁ d₁)
    (widthBlend w global p₂ d₂) pc dc hdc hpc).2
  have hx₁ : widthBlend w personal p₁ d₁ ≤ cap := le_trans h₁ (max_le hw hpersonal)
  have hx₂ : widthBlend w global p₂ d₂ ≤ cap := le_trans h₂ (max_le hw hglobal)
  exact le_trans hc (max_le hx₁ hx₂)
-- END TARGET swarm_width_bound

-- BEGIN TARGET generated_width_bound
theorem generated_width_bound (initial : List ℕ) (cap : ℕ)
    (hinit : ∀ w ∈ initial, w ≤ cap) {w : ℕ} (hw : GeneratedWidth initial w) :
    w ≤ cap := by
  induction hw with
  | seed w hw => exact hinit w hw
  | @blend w v p d hd hp hw hv ihw ihv =>
    exact le_trans (width_interval w v p d hd hp).2 (max_le ihw ihv)
-- END TARGET generated_width_bound

-- BEGIN TARGET row_choices_exact
theorem row_choices_exact {α : Type*} (w : ℕ) (x : List α) (r : List (Option α)) :
    r ∈ rowChoices w x ↔ ungap r = x ∧ r.length = w := by
  induction w generalizing x r with
  | zero =>
    cases x <;> cases r <;> simp [rowChoices, ungap]
  | succ w ih =>
    cases x with
    | nil =>
      cases r with
      | nil => simp [rowChoices]
      | cons a r =>
        have h := ih [] r
        have e : rowChoices w ([] : List α) = [List.replicate w none] := by
          cases w <;> rfl
        rw [e, List.mem_singleton] at h
        cases a <;> simp [rowChoices, List.replicate_succ, h, ungap] at *
    | cons x xs =>
      cases r with
      | nil => simp [rowChoices]
      | cons a r =>
        cases a <;> simp [rowChoices, ih, ungap, eq_comm, and_assoc, and_left_comm, and_comm]
-- END TARGET row_choices_exact

-- BEGIN TARGET row_choices_count
theorem row_choices_count {α : Type*} (w : ℕ) (x : List α) :
    (rowChoices w x).length = w.choose x.length ∧ (rowChoices w x).Nodup := by
  induction w generalizing x with
  | zero => cases x <;> simp [rowChoices]
  | succ w ih =>
    cases x with
    | nil => simp [rowChoices]
    | cons x xs =>
      constructor
      · simp [rowChoices, (ih xs).1, (ih (x :: xs)).1, Nat.choose_succ_succ]
      · rw [rowChoices, List.nodup_append]
        refine ⟨(ih xs).2.map (by intro a b h; simpa using h),
          (ih (x :: xs)).2.map (by intro a b h; simpa using h), ?_⟩
        simp
-- END TARGET row_choices_count

-- BEGIN TARGET layouts_exact
theorem layouts_exact {α : Type*} (w : ℕ) (xs : List (List α)) (rs : List (List (Option α))) :
    rs ∈ layouts w xs ↔ rs.map ungap = xs ∧ ∀ r ∈ rs, r.length = w := by
  induction xs generalizing rs with
  | nil => cases rs <;> simp [layouts]
  | cons x xs ih =>
    cases rs with
    | nil => simp [layouts]
    | cons r rs =>
      simp [layouts, row_choices_exact, ih, and_left_comm, and_assoc, and_comm]
-- END TARGET layouts_exact

-- BEGIN TARGET layouts_count
theorem layouts_count {α : Type*} (w : ℕ) (xs : List (List α)) :
    (layouts w xs).length = (xs.map fun x => w.choose x.length).prod ∧
    (layouts w xs).Nodup := by
  induction xs with
  | nil => simp [layouts]
  | cons x xs ih =>
    constructor
    · simp only [layouts, List.length_flatMap, List.length_map, List.map_const',
        List.sum_replicate, smul_eq_mul, (row_choices_count w x).1, ih.1, List.map_cons,
        List.prod_cons]
    · rw [layouts, List.nodup_flatMap]
      refine ⟨fun r _ => ih.2.map (by intro a b h; simpa using h), ?_⟩
      apply (row_choices_count w x).2.imp
      intro a b h
      simp [Function.onFun, List.disjoint_iff_ne, h]
-- END TARGET layouts_count

-- BEGIN TARGET sweep_exact
theorem sweep_exact {α : Type*} (cap : ℕ) (xs : List (List α))
    (z : ℕ × List (List (Option α))) :
    z ∈ sweep cap xs ↔ admissible cap xs z := by
  rcases z with ⟨w,rs⟩
  simp [sweep, admissible, layouts_exact, and_comm, and_left_comm, and_assoc]
-- END TARGET sweep_exact

-- BEGIN TARGET sweep_count
theorem sweep_count {α : Type*} (cap : ℕ) (xs : List (List α)) :
    (sweep cap xs).length =
        ((List.range (cap+1)).map fun w => (xs.map fun x => w.choose x.length).prod).sum ∧
    (sweep cap xs).Nodup := by
  constructor
  · simp [sweep, List.length_flatMap, fun w => (layouts_count w xs).1]
  · rw [sweep, List.nodup_flatMap]
    refine ⟨fun w _ => (layouts_count w xs).2.map (by intro a b h; simpa using h), ?_⟩
    apply List.nodup_range.imp
    intro a b h
    simp [Function.onFun, List.disjoint_iff_ne, h]
-- END TARGET sweep_count

-- BEGIN TARGET best_spec
theorem best_spec {β : Type*} {S : Type*} [LinearOrder S] (f : β → S) (b : β)
    (l : List β) :
    best f b l ∈ b :: l ∧ ∀ x ∈ b :: l, f x ≤ f (best f b l) := by
  induction l generalizing b with
  | nil => simp [best]
  | cons x xs ih =>
    rw [best]
    split
    · rename_i h
      obtain ⟨hm, hf⟩ := ih x
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.le.trans (hf x (by simp))
      · exact hf a ha
    · rename_i h
      obtain ⟨hm,hf⟩ := ih b
      constructor
      · simp only [List.mem_cons] at hm ⊢
        tauto
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact hf a (by simp)
        · exact (le_of_not_gt h).trans (hf b (by simp))
        · exact hf a (by simp [ha])
-- END TARGET best_spec

-- BEGIN TARGET sweep_optimal
theorem sweep_optimal {α S : Type*} [LinearOrder S] (cap : ℕ) (xs : List (List α))
    (f : ℕ × List (List (Option α)) → S) (b : ℕ × List (List (Option α)))
    (l : List (ℕ × List (List (Option α)))) (hb : admissible cap xs b)
    (hl : ∀ a ∈ l, admissible cap xs a) (hs : sweep cap xs ⊆ l) :
    admissible cap xs (best f b l) ∧
      ∀ z, admissible cap xs z → f z ≤ f (best f b l) := by
  obtain ⟨hm,hf⟩ := best_spec f b l
  constructor
  · rcases List.mem_cons.mp hm with hm | hm
    · rwa [hm]
    · exact hl _ hm
  · exact fun z hz => hf z (List.mem_cons_of_mem _ (hs ((sweep_exact _ _ _).mpr hz)))
-- END TARGET sweep_optimal

-- BEGIN TARGET block_escape
theorem block_escape {α S : Type*} [LinearOrder S] (w : ℕ) (xs : List (List α))
    (f : List (List (Option α)) → S) (b z : List (List (Option α)))
    (hb : b.map ungap = xs) (hw : ∀ r ∈ b, r.length = w)
    (hz : z.map ungap = xs) (hv : ∀ r ∈ z, r.length = w) (hf : f b < f z) :
    (best f b (layouts w xs)).map ungap = xs ∧
    (∀ r ∈ best f b (layouts w xs), r.length = w) ∧
    f b < f (best f b (layouts w xs)) := by
  obtain ⟨hm,ho⟩ := best_spec f b (layouts w xs)
  have ha : best f b (layouts w xs) ∈ layouts w xs := by
    rcases List.mem_cons.mp hm with hm | hm
    · rw [hm]
      exact (layouts_exact _ _ _).mpr ⟨hb,hw⟩
    · exact hm
  obtain ⟨hu,hv'⟩ := (layouts_exact _ _ _).mp ha
  exact ⟨hu,hv',hf.trans_le (ho z (List.mem_cons_of_mem _ ((layouts_exact _ _ _).mpr ⟨hz,hv⟩)))⟩
-- END TARGET block_escape

-- BEGIN TARGET block_cost
theorem block_cost {α : Type*} (w s : ℕ) (xs : List (List α))
    (hs : ∀ x ∈ xs, w - x.length ≤ s) :
    (layouts w xs).length ≤ ((w+1)^s)^xs.length := by
  rw [(layouts_count w xs).1]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', List.mem_cons,
      forall_eq_or_imp] at *
    refine Nat.mul_le_mul ?_ (ih hs.2)
    by_cases hx : x.length ≤ w
    · rw [← Nat.choose_symm hx]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ w) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.1))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
-- END TARGET block_cost

end GapBudgetChallenge
