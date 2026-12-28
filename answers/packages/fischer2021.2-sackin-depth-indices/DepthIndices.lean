import Mathlib.Tactic

namespace DepthIndices

inductive Tree | leaf | fork (left right : Tree)

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

def score (f : ℕ → ℝ) : Tree → ℕ → ℝ
  | .leaf, d => f d
  | .fork l r, d => score f l (d+1) + score f r (d+1)

def every (P : ℕ → Prop) : Tree → ℕ → Prop
  | .leaf, d => P d
  | .fork l r, d => every P l (d+1) ∧ every P r (d+1)

/-- Cost of expanding one leaf at depth d. -/
def increment (f : ℕ → ℝ) (d : ℕ) := 2*f (d+1)-f d

noncomputable def gap (f : ℕ → ℝ) (k d : ℕ) :=
  f d - (increment f k + (f k-increment f k)*((1/2 : ℝ)^d/(1/2 : ℝ)^k))

private theorem gap_at (f : ℕ → ℝ) (k : ℕ) : gap f k k = 0 := by
  simp [gap]

private theorem step (f : ℕ → ℝ) (k d : ℕ) :
    2*gap f k (d+1)-gap f k d = increment f d-increment f k := by
  simp only [gap,pow_succ,increment]; ring

private theorem next_gap (f : ℕ → ℝ) (k : ℕ) : gap f k (k+1) = 0 := by
  linarith only [step f k k,gap_at f k]

/-- Discrete convexity on the positive dyadic depth grid. -/
theorem nonnegative_gap {f : ℕ → ℝ} (m : Monotone (fun i => increment f (i+1)))
    {k d : ℕ} (hk : 1≤k) (hd : 1≤d) : 0 ≤ gap f k d := by
  have up : ∀ t, 0 ≤ gap f k (k+t) := by
    intro t
    induction t with
    | zero => simp [gap_at]
    | succ t ih =>
      have inc := m (show k-1 ≤ k+t-1 by omega)
      simp only [show k-1+1=k by omega,show k+t-1+1=k+t by omega] at inc
      rw [← Nat.add_assoc]
      linarith only [step f k (k+t),ih,inc]
  have down : ∀ t, 1 ≤ k-t → 0 ≤ gap f k (k-t) := by
    intro t
    induction t with
    | zero => simp [gap_at]
    | succ t ih =>
      intro pos
      have prev := ih (by omega)
      have inc := m (show k-(t+1)-1 ≤ k-1 by omega)
      simp only [show k-(t+1)-1+1=k-(t+1) by omega,show k-1+1=k by omega] at inc
      have rec := step f k (k-(t+1))
      rw [show k-(t+1)+1=k-t by omega] at rec
      linarith only [prev,rec,inc]
  by_cases le : k ≤ d
  · simpa only [show k+(d-k)=d by omega] using up (d-k)
  · have eq : k-(k-d)=d := by omega
    simpa only [eq] using down (k-d) (by omega)

theorem gap_zero_iff {f : ℕ → ℝ} (m : StrictMono (fun i => increment f (i+1)))
    {k d : ℕ} (hk : 1≤k) (hd : 1≤d) : gap f k d = 0 ↔ d=k ∨ d=k+1 := by
  constructor
  · intro z
    by_contra! bad
    by_cases lt : d<k
    · have inc := m (show d-1<k-1 by omega)
      simp only [show d-1+1=d by omega,show k-1+1=k by omega] at inc
      have pos := nonnegative_gap m.monotone hk (show 1≤d+1 by omega)
      linarith only [step f k d,z,pos,inc]
    · have inc := m (show k-1 < d-1-1 by omega)
      simp only [show k-1+1=k by omega,show d-1-1+1=d-1 by omega] at inc
      have pos := nonnegative_gap m.monotone hk (show 1≤d-1 by omega)
      have rec := step f k (d-1)
      rw [show d-1+1=d by omega] at rec
      linarith only [rec,z,pos,inc]
  · rintro (rfl|rfl)
    · exact gap_at _ _
    · exact next_gap _ _

theorem score_decomposition (f : ℕ → ℝ) (t : Tree) (k d : ℕ) :
    score f t d = score (gap f k) t d + increment f k * leaves t +
      (f k-increment f k)*((1/2 : ℝ)^d/(1/2 : ℝ)^k) := by
  induction t generalizing d with
  | leaf => simp [score,leaves,gap]; ring
  | fork l r il ir =>
    simp only [score,leaves,Nat.cast_add]
    rw [il (d+1),ir (d+1)]
    simp only [pow_succ]; ring

private theorem sub_nonneg {f : ℕ → ℝ} (m : Monotone (fun i => increment f (i+1)))
    {k : ℕ} (hk : 1≤k) (t : Tree) (d : ℕ) (hd : 1≤d) : 0 ≤ score (gap f k) t d := by
  induction t generalizing d with
  | leaf => exact nonnegative_gap m hk hd
  | fork l r il ir => exact add_nonneg (il _ (by omega)) (ir _ (by omega))

private theorem sub_zero {f : ℕ → ℝ} (m : StrictMono (fun i => increment f (i+1)))
    {k : ℕ} (hk : 1≤k) (t : Tree) (d : ℕ) (hd : 1≤d) :
    score (gap f k) t d = 0 ↔ every (fun x => x=k ∨ x=k+1) t d := by
  induction t generalizing d with
  | leaf => exact gap_zero_iff m hk hd
  | fork l r il ir =>
    have hl := sub_nonneg m.monotone hk l (d+1) (by omega)
    have hr := sub_nonneg m.monotone hk r (d+1) (by omega)
    simp only [score,every,← il (d+1) (by omega),← ir (d+1) (by omega)]
    constructor
    · intro eq; constructor <;> linarith
    · rintro ⟨a,b⟩; rw [a,b,add_zero]

def band (t : Tree) (k : ℕ) := every (fun x => x=k ∨ x=k+1) t 0
noncomputable def optimum (f : ℕ → ℝ) (k n : ℕ) :=
  increment f k * n + (f k-increment f k)/(1/2 : ℝ)^k

theorem lower_bound {f : ℕ → ℝ} (m : Monotone (fun i => increment f (i+1)))
    {k : ℕ} (hk : 1≤k) (l r : Tree) :
    optimum f k (leaves (.fork l r)) ≤ score f (.fork l r) 0 := by
  rw [score_decomposition f (.fork l r) k 0]
  simp only [optimum,pow_zero,mul_one_div,score]
  linarith only [sub_nonneg m hk l 1 (by decide), sub_nonneg m hk r 1 (by decide)]

theorem equality_iff {f : ℕ → ℝ} (m : StrictMono (fun i => increment f (i+1)))
    {k : ℕ} (hk : 1≤k) (l r : Tree) :
    score f (.fork l r) 0 = optimum f k (leaves (.fork l r)) ↔ band (.fork l r) k := by
  rw [score_decomposition f (.fork l r) k 0]
  simp only [optimum,pow_zero,mul_one_div,score,band,every,← sub_zero m hk l 1 (by decide),
    ← sub_zero m hk r 1 (by decide)]
  have hl := sub_nonneg m.monotone hk l 1 (by decide)
  have hr := sub_nonneg m.monotone hk r 1 (by decide)
  constructor
  · intro eq; constructor <;> linarith
  · rintro ⟨a,b⟩; rw [a,b]; ring


/-- Expand the first t leaves of a complete k-level tree. -/
def balanced : ℕ → ℕ → Tree
  | 0,t => if t=0 then .leaf else .fork .leaf .leaf
  | k+1,t => .fork (balanced k (min t (2^k))) (balanced k (t-2^k))

theorem balanced_leaves (k t : ℕ) (ht : t≤2^k) : leaves (balanced k t)=2^k+t := by
  induction k generalizing t with
  | zero => interval_cases t <;> rfl
  | succ k ih =>
    rw [pow_succ] at ht ⊢
    simp only [balanced,leaves]
    rw [ih _ (min_le_right _ _),ih _ (by omega)]
    omega

theorem balanced_profile (k t d : ℕ) :
    every (fun x => x=d+k ∨ x=d+k+1) (balanced k t) d := by
  induction k generalizing t d with
  | zero =>
    by_cases h : t=0 <;> simp [h,balanced,every]
  | succ k ih =>
    simp only [balanced,every]
    rw [show d+(k+1)=(d+1)+k by omega]
    exact ⟨ih _ _, ih _ _⟩

/-- Replace each leaf of a complete h-level tree by a copy of t. -/
def replicate : ℕ → Tree → Tree
  | 0,t => t
  | h+1,t => .fork (replicate h t) (replicate h t)

theorem replicate_score (f : ℕ → ℝ) (h d : ℕ) (t : Tree) :
    score f (replicate h t) d = (2:ℝ)^h * score f t (d+h) := by
  induction h generalizing d with
  | zero => simp [replicate]
  | succ h ih =>
    simp only [replicate,score,ih,pow_succ]
    rw [show d+1+h=d+(h+1) by omega]
    ring

def cherry : Tree := .fork .leaf .leaf
def fourBalanced : Tree := .fork cherry cherry
def fourComb : Tree := .fork .leaf (.fork .leaf cherry)

theorem test_gap (f : ℕ → ℝ) (h : ℕ) :
    score f (replicate h fourComb) 0 - score f (replicate h fourBalanced) 0 =
      (2:ℝ)^h * (increment f (h+2)-increment f (h+1)) := by
  simp only [replicate_score,Nat.zero_add,fourComb,fourBalanced,cherry,score,increment]
  ring

/-- Tests on just two concrete shapes at each power-of-two size characterize
the strict increment condition, hence the minimizers at all intermediate sizes. -/
theorem strict_tests_iff (f : ℕ → ℝ) :
    (∀ h, score f (replicate h fourBalanced) 0 < score f (replicate h fourComb) 0) ↔
    StrictMono (fun i => increment f (i+1)) := by
  constructor
  · intro tests
    apply strictMono_nat_of_lt_succ
    intro h
    have pos : 0 < score f (replicate h fourComb) 0 - score f (replicate h fourBalanced) 0 :=
      sub_pos.mpr (tests h)
    rw [test_gap] at pos
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < (2:ℝ)^h)).mp pos)
  · intro m h
    apply sub_pos.mp
    rw [test_gap]
    exact mul_pos (by positivity) (sub_pos.mpr (m (Nat.lt_succ_self h)))


def IsMinimum (f : ℕ → ℝ) (t : Tree) : Prop :=
  ∀ u : Tree, leaves u = leaves t → score f t 0 ≤ score f u 0

private theorem zero_of_band (f : ℕ → ℝ) (k : ℕ) (t : Tree) (d : ℕ)
    (h : every (fun x => x=k ∨ x=k+1) t d) : score (gap f k) t d = 0 := by
  induction t generalizing d with
  | leaf =>
    rcases h with rfl|rfl
    · exact gap_at _ _
    · exact next_gap _ _
  | fork l r hl hr =>
    change _ ∧ _ at h
    simp only [score,hl _ h.1,hr _ h.2,add_zero]

theorem band_score {t : Tree} {k : ℕ} (f : ℕ → ℝ) (h : band t k) :
    score f t 0 = optimum f k (leaves t) := by
  rw [score_decomposition f t k 0,zero_of_band f k t 0 h]
  simp [optimum,div_eq_mul_inv]

/-- Every Sackin-minimal depth profile minimizes every nondecreasing-increment loss. -/
theorem band_minimizes {f : ℕ → ℝ} (m : Monotone (fun j => increment f (j+1)))
    {k : ℕ} (hk : 1≤k) {t : Tree} (n : 2≤leaves t) (b : band t k) : IsMinimum f t := by
  intro u hu
  rw [band_score f b,←hu]
  cases u with
  | leaf => simp [leaves] at hu; omega
  | fork l r => exact lower_bound m hk _ _

theorem minimizer_iff {f : ℕ → ℝ} (m : StrictMono (fun j => increment f (j+1)))
    {k : ℕ} (hk : 1≤k) (t : Tree) (lo : 2^k ≤ leaves t) (hi : leaves t ≤ 2^(k+1)) :
    IsMinimum f t ↔ band t k := by
  have size : 2 ≤ leaves t := (show 2 ≤ 2^k by
    calc
      2 = 2^(1:ℕ) := by norm_num
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk).trans lo
  refine ⟨?_, band_minimizes m.monotone hk size⟩
  intro best
  have ht : leaves t-2^k ≤ 2^k := by rw [pow_succ] at hi; omega
  have count : leaves (balanced k (leaves t-2^k)) = leaves t := by
    rw [balanced_leaves k _ ht]; omega
  have hb : band (balanced k (leaves t-2^k)) k := by
    simpa [band] using balanced_profile k (leaves t-2^k) 0
  have upper := best _ count
  rw [band_score f hb,count] at upper
  cases t with
  | leaf => simp [leaves] at size
  | fork l r => exact (equality_iff m hk l r).1 (le_antisymm upper (lower_bound m.monotone hk _ _))

theorem weak_tests_iff (f : ℕ → ℝ) :
    (∀ h, score f (replicate h fourBalanced) 0 ≤ score f (replicate h fourComb) 0) ↔
    Monotone (fun i => increment f (i+1)) := by
  constructor
  · intro tests
    apply monotone_nat_of_le_succ
    intro h
    have pos := _root_.sub_nonneg.mpr (tests h)
    rw [test_gap] at pos
    exact _root_.sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity : 0 < (2:ℝ)^h)).mp pos)
  · intro m h
    apply _root_.sub_nonneg.mp
    rw [test_gap]
    exact mul_nonneg (by positivity) (_root_.sub_nonneg.mpr (m (Nat.le_succ h)))


theorem sackin_minimizers {k : ℕ} (hk : 1≤k) (t : Tree)
    (lo : 2^k ≤ leaves t) (hi : leaves t ≤ 2^(k+1)) :
    IsMinimum (fun d : ℕ => (d:ℝ)) t ↔ band t k := by
  apply minimizer_iff _ hk t lo hi
  apply strictMono_nat_of_lt_succ
  intro j
  simp [increment]; linarith

/-- A necessary and sufficient sign for the change of geometric increments. -/
theorem geometric_step (z : ℝ) (d : ℕ) :
    increment (fun i => z^i) (d+1)-increment (fun i => z^i) d =
       z^d*((2*z-1)*(z-1)) := by simp only [increment,pow_succ]; ring

theorem geometric_minimizers {z : ℝ} (pos : 0<z) (sign : 0<(2*z-1)*(z-1))
    {k : ℕ} (hk : 1≤k) (t : Tree) (lo : 2^k ≤ leaves t) (hi : leaves t ≤ 2^(k+1)) :
    IsMinimum (fun d => z^d) t ↔ band t k := by
  apply minimizer_iff _ hk t lo hi
  apply strictMono_nat_of_lt_succ
  intro j
  apply sub_pos.mp
  rw [geometric_step]
  exact mul_pos (pow_pos pos _) sign

theorem neg_geometric_minimizers {z : ℝ} (pos : 0<z) (sign : (2*z-1)*(z-1)<0)
    {k : ℕ} (hk : 1≤k) (t : Tree) (lo : 2^k ≤ leaves t) (hi : leaves t ≤ 2^(k+1)) :
    IsMinimum (fun d => -(z^d)) t ↔ band t k := by
  apply minimizer_iff _ hk t lo hi
  apply strictMono_nat_of_lt_succ
  intro j
  have diff := geometric_step z (j+1)
  have neg := mul_neg_of_pos_of_neg (pow_pos pos (j+1)) sign
  simp only [increment] at *
  linarith only [diff,neg]

noncomputable def negEntropy (d : ℕ) : ℝ := -(d:ℝ)*(1/2)^d

theorem shannon_minimizers {k : ℕ} (hk : 1≤k) (t : Tree)
    (lo : 2^k ≤ leaves t) (hi : leaves t ≤ 2^(k+1)) :
    IsMinimum negEntropy t ↔ band t k := by
  apply minimizer_iff _ hk t lo hi
  apply strictMono_nat_of_lt_succ
  intro j
  have pos := pow_pos (by norm_num : 0<(1/2:ℝ)) j
  simp only [increment,negEntropy,pow_succ,Nat.cast_add,Nat.cast_one]
  linarith only [pos]


theorem replicate_leaves (h : ℕ) (t : Tree) : leaves (replicate h t) = 2^h*leaves t := by
  induction h with
  | zero => simp [replicate]
  | succ h ih => simp only [replicate,leaves,ih,pow_succ]; ring

theorem replicate_every (h : ℕ) (t : Tree) (P : ℕ → Prop) (d : ℕ) :
    every P (replicate h t) d ↔ every P t (d+h) := by
  induction h generalizing d with
  | zero => simp [replicate]
  | succ h ih =>
    simp only [replicate,every,ih,and_self_iff]
    rw [show d+1+h=d+(h+1) by omega]

private theorem geometry (h : ℕ) :
    leaves (replicate h fourBalanced) = 2^(h+2) ∧
    leaves (replicate h fourComb) = leaves (replicate h fourBalanced) ∧
    band (replicate h fourBalanced) (h+2) ∧ ¬band (replicate h fourComb) (h+2) := by
  simp only [replicate_leaves,leaves,fourBalanced,fourComb,cherry,pow_add,band,replicate_every,
    Nat.zero_add,every]
  norm_num

/-- Exact global classification for every nontrivial tree and every admissible scale k. -/
theorem classification (f : ℕ → ℝ) :
    (∀ k : ℕ, 1≤k → ∀ t : Tree, 2^k ≤ leaves t → leaves t ≤ 2^(k+1) →
        (IsMinimum f t ↔ band t k)) ↔ StrictMono (fun i => increment f (i+1)) := by
  refine ⟨?_, fun m k hk t lo hi => minimizer_iff m hk t lo hi⟩
  intro all
  apply (strict_tests_iff f).mp
  intro h
  obtain ⟨size,same,good,bad⟩ := geometry h
  have cap : (2:ℕ)^(h+2) ≤ 2^(h+2+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have opt := (all (h+2) (by omega) _ size.ge (size.le.trans cap)).2 good
  have notOpt : ¬ IsMinimum f (replicate h fourComb) := by
    exact fun m => bad ((all (h+2) (by omega) _ (same.trans size).ge ((same.trans size).le.trans cap)).1 m)
  apply lt_of_le_of_ne (opt _ same)
  intro eq
  apply notOpt
  intro u hu
  exact eq ▸ opt u (hu.trans same)

theorem weak_classification (f : ℕ → ℝ) :
    (∀ k : ℕ, 1≤k → ∀ t : Tree, 2≤leaves t → band t k → IsMinimum f t) ↔
      Monotone (fun i => increment f (i+1)) := by
  refine ⟨?_, fun m k hk t n b => band_minimizes m hk n b⟩
  intro all
  apply (weak_tests_iff f).mp
  intro h
  obtain ⟨size,same,good,_⟩ := geometry h
  have minsize : 2 ≤ leaves (replicate h fourBalanced) := by
    rw [size]
    exact (show (2:ℕ)^1 ≤ 2^(h+2) from Nat.pow_le_pow_right (by decide) (by omega))
  exact all (h+2) (by omega) _ minsize good _ same

/-- One charge for each leaf outside the two optimal depths. -/
def offBand (k d : ℕ) : ℝ := if d=k ∨ d=k+1 then 0 else 1

/-- A one-sided neighboring increment suffices at depth one. -/
theorem per_leaf_stability {f : ℕ → ℝ} (m : Monotone (fun i => increment f (i+1)))
    {k d : ℕ} (hk : 1≤k) (hd : 1≤d) {c : ℝ}
    (left : 2≤k → c ≤ increment f k - increment f (k-1))
    (right : 2*c ≤ increment f (k+1) - increment f k) :
    c * offBand k d ≤ gap f k d := by
  unfold offBand
  split_ifs with b
  · simpa using nonnegative_gap m hk hd
  · rw [mul_one]
    by_cases h : d<k
    · have cmp := m (show d-1 ≤ (k-1)-1 by omega)
      simp only [show d-1+1=d by omega,show k-1-1+1=k-1 by omega] at cmp
      linarith only [step f k d, nonnegative_gap m hk (show 1≤d+1 by omega),cmp,left (by omega)]
    · have cmp := m (show k ≤ d-1-1 by omega)
      simp only [show d-1-1+1=d-1 by omega] at cmp
      have rec := step f k (d-1)
      rw [show d-1+1=d by omega] at rec
      linarith only [rec, nonnegative_gap m hk (show 1≤d-1 by omega),cmp,right]

theorem stability {f : ℕ → ℝ} (m : Monotone (fun i => increment f (i+1)))
    {k : ℕ} (hk : 1≤k) {c : ℝ}
    (left : 2≤k → c ≤ increment f k - increment f (k-1))
    (right : 2*c ≤ increment f (k+1) - increment f k) (l r : Tree) :
    c * score (offBand k) (.fork l r) 0 ≤
      score f (.fork l r) 0 - optimum f k (leaves (.fork l r)) := by
  have sum_le (u : Tree) (d : ℕ) (hd : 1≤d) :
      c * score (offBand k) u d ≤ score (gap f k) u d := by
    induction u generalizing d with
    | leaf => exact per_leaf_stability m hk hd left right
    | fork x y ix iy =>
      simp only [score,mul_add]
      exact add_le_add (ix _ (by omega)) (iy _ (by omega))
  rw [score_decomposition f (.fork l r) k 0]
  simp only [score,optimum,pow_zero,mul_one_div,mul_add]
  linarith only [sum_le l 1 (by decide),sum_le r 1 (by decide)]

theorem optimum_expanded (f : ℕ → ℝ) (k n : ℕ) :
    optimum f k n = ((2:ℝ)^(k+1)-n)*f k + (2*n-((2:ℝ)^(k+1)))*f (k+1) := by
  have power : (1/2:ℝ)^k = ((2:ℝ)^k)⁻¹ := by rw [one_div,inv_pow]
  unfold optimum
  rw [power, div_inv_eq_mul]
  simp only [increment,pow_succ]
  ring

end DepthIndices
