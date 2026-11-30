import DepthIndices
import DigitSum

/-! The digit-sum/Sackin characterization of global Colless minimizers. -/
namespace CollessCounts
open DepthIndices

def imbalance (a b : ℕ) : ℕ := max a b - min a b

def colless : Tree → ℕ
  | .leaf => 0
  | .fork l r => colless l + colless r + imbalance (leaves l) (leaves r)

/-- Sum over all internal vertices of the smaller daughter-clade size. -/
def smallDaughter : Tree → ℕ
  | .leaf => 0
  | .fork l r => smallDaughter l + smallDaughter r + min (leaves l) (leaves r)

def sackin : Tree → ℕ
  | .leaf => 0
  | .fork l r => sackin l + sackin r + (leaves l + leaves r)

def IsCollessMinimum (t : Tree) : Prop :=
  ∀ u : Tree, leaves u = leaves t → colless t ≤ colless u

theorem sackin_identity (t : Tree) : sackin t = colless t + 2*smallDaughter t := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [colless,sackin,smallDaughter,hl,hr,imbalance]
    omega

theorem score_sackin (t : Tree) (d : ℕ) :
    score (fun x : ℕ => (x:ℝ)) t d = (sackin t:ℝ) + (leaves t:ℝ)*d := by
  induction t generalizing d with
  | leaf => simp [score,sackin,leaves]
  | fork l r hl hr => simp [score,sackin,leaves,hl,hr]; ring

theorem smallDaughter_bound (t : Tree) : smallDaughter t ≤ digitTotal (leaves t) := by
  induction t with
  | leaf => simp [smallDaughter]
  | fork l r hl hr =>
    simp only [smallDaughter,leaves]
    exact (Nat.add_le_add_right (Nat.add_le_add hl hr) _).trans (merge_bound _ _)

/-- An explicit reference tree distributing the extra leaves as evenly as possible
between the two halves of the perfect skeleton. -/
def halfTree : ℕ → ℕ → Tree
  | 0,s => if s=0 then .leaf else .fork .leaf .leaf
  | h+1,s => .fork (halfTree h (s/2)) (halfTree h ((s+1)/2))

theorem halfTree_profile (h s d : ℕ) :
    every (fun x => x=d+h ∨ x=d+h+1) (halfTree h s) d := by
  induction h generalizing s d with
  | zero => by_cases e : s=0 <;> simp [halfTree,e,every]
  | succ h ih =>
    simp only [halfTree,every]
    rw [show d+(h+1)=d+1+h by omega]
    exact ⟨ih _ _,ih _ _⟩

theorem halfTree_count (h s : ℕ) (hs : s ≤ 2^h) :
    leaves (halfTree h s) = 2^h+s ∧ smallDaughter (halfTree h s) = digitTotal (2^h+s) := by
  induction h generalizing s with
  | zero =>
    have : s≤1 := by simpa using hs
    have one : ones 1 = 1 := by simpa using ones_odd 0
    interval_cases s <;> norm_num [halfTree,leaves,smallDaughter,digitTotal_succ,one,digitTotal_even]
  | succ h ih =>
    rw [pow_succ] at hs ⊢
    have ⟨cl,vl⟩ := ih (s/2) (by omega)
    have ⟨cr,vr⟩ := ih ((s+1)/2) (by omega)
    have low : (2^h*2+s)/2 = 2^h+s/2 := by omega
    have high : (2^h*2+s+1)/2 = 2^h+(s+1)/2 := by omega
    have halves := half_exact (2^h*2+s)
    rw [low,high] at halves
    simp only [halfTree,smallDaughter,leaves,cl,cr,vl,vr,min_eq_left (by omega : 2^h+s/2 ≤ 2^h+(s+1)/2)]
    exact ⟨by omega,halves⟩

private theorem positive_leaves (t : Tree) : 1 ≤ leaves t := by
  induction t <;> simp_all [leaves]; omega

private theorem one_leaf (t : Tree) (one : leaves t = 1) : t=.leaf := by
  cases t with
  | leaf => rfl
  | fork l r => have := positive_leaves l; have := positive_leaves r; simp [leaves] at one; omega

private theorem tiny_shape (t : Tree) (tiny : leaves t ≤ 2) :
    t=.leaf ∨ t=.fork .leaf .leaf := by
  cases t with
  | leaf => exact .inl rfl
  | fork l r =>
    have := positive_leaves l; have := positive_leaves r
    simp only [leaves] at tiny
    exact .inr (by rw [one_leaf l (by omega),one_leaf r (by omega)])

private theorem sackin_band (k : ℕ) (t : Tree) (lo : 2^k ≤ leaves t) (hi : leaves t ≤ 2^(k+1)) :
    (∀ u, leaves u = leaves t → sackin t ≤ sackin u) ↔ band t k := by
  by_cases hk : k=0
  · subst k
    have th := tiny_shape t (by simpa using hi)
    constructor
    · intro _; rcases th with rfl|rfl <;> simp [band,every]
    · intro _ u hu
      have uh := tiny_shape u (by simpa [hu] using hi)
      rcases th with rfl|rfl <;> rcases uh with rfl|rfl <;> simp_all [sackin,leaves]
  · rw [←sackin_minimizers (by omega : 1≤k) t lo hi]
    simp only [IsMinimum,score_sackin,Nat.cast_zero,mul_zero,add_zero,Nat.cast_le]

/-- For each admissible two-depth band, global optimality is exactly simultaneous
Sackin optimality and saturation of the summatory digit-sum bound. -/
theorem minimum_iff_band (k : ℕ) (t : Tree) (lo : 2^k ≤ leaves t) (hi : leaves t ≤ 2^(k+1)) :
    IsCollessMinimum t ↔ band t k ∧ smallDaughter t = digitTotal (leaves t) := by
  let s := leaves t - 2^k
  have range : s ≤ 2^k := by dsimp [s]; rw [pow_succ] at hi; omega
  let b := halfTree k s
  obtain ⟨cb,vb⟩ := halfTree_count k s range
  have size : 2^k+s = leaves t := by dsimp [s]; omega
  rw [size] at cb vb
  change leaves b = leaves t at cb
  change smallDaughter b = digitTotal (leaves t) at vb
  have bb : band b k := by simpa only [b,band,zero_add] using halfTree_profile k s 0
  have opt := (sackin_band k b (cb ▸ lo) (cb ▸ hi)).2 bb
  have sb := opt t cb.symm
  have eqb := sackin_identity b
  have eqt := sackin_identity t
  have ub := smallDaughter_bound t
  constructor
  · intro best
    have cmp := best b cb
    have same : sackin t = sackin b := by omega
    exact ⟨(sackin_band k t lo hi).1 (fun u hu => same ▸ opt u (hu.trans cb.symm)),by omega⟩
  · rintro ⟨bt,sat⟩ u hu
    have lower := (sackin_band k t lo hi).2 bt u hu
    have upper := smallDaughter_bound u
    rw [hu] at upper
    have := sackin_identity u
    omega

end CollessCounts
