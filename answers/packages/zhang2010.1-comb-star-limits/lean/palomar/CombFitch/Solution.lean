import Mathlib

noncomputable section

namespace CombFitchChallenge

open scoped BigOperators

inductive FitchState where
  | yes | no | tie
  deriving DecidableEq

open FitchState

def states : Finset FitchState := {yes, no, tie}
def binaryStates : Finset FitchState := {yes, no}

def fitch : FitchState → FitchState → FitchState
  | yes, yes => yes
  | no, no => no
  | yes, no => tie
  | no, yes => tie
  | tie, s => s
  | s, tie => s

def flip : FitchState → FitchState
  | yes => no
  | no => yes
  | tie => tie

abbrev Law := FitchState → ℝ

def total (p : Law) : ℝ := p yes + p no + p tie
def ambiguity (p : Law) : ℝ := p tie
def bias (p : Law) : ℝ := p yes - p no
def accuracy (p : Law) : ℝ := p yes + p tie / 2

def leafLaw (x : ℝ) : Law
  | yes => (1 + x) / 2
  | no => (1 - x) / 2
  | tie => 0

def pureYes : Law
  | yes => 1
  | _ => 0

def edgeLaw (a : ℝ) (p : Law) : Law :=
  fun s => (1 + a) / 2 * p s + (1 - a) / 2 * p (flip s)

/-- The nine cases of the deterministic Fitch rule, grouped by output set. -/
def merge (p q : Law) : Law
  | yes => p yes * q yes + p yes * q tie + p tie * q yes
  | no => p no * q no + p no * q tie + p tie * q no
  | tie => p yes * q no + p no * q yes + p tie * q tie

def pushforward (p q : Law) (s : FitchState) : ℝ :=
  ∑ i ∈ states, ∑ j ∈ states, if fitch i j = s then p i * q j else 0

/-- An n+1-leaf comb with all internal evolutionary edges contracted.
The binary resolution, and hence the Fitch rule, is retained. -/
def collapsedLaw (x : ℝ) : ℕ → Law
  | 0 => leafLaw x
  | n + 1 => merge (collapsedLaw x n) (leafLaw x)

/-- Product of the first n successive edge correlations. -/
def pathProduct (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => a n * pathProduct a n

/-- A genuine ultrametric comb with n internal vertices and n+1 leaves for n≥1.
The value at n=0 is a virtual known-state leaf used only in the recursion. -/
def combLaw (a : ℕ → ℝ) : ℕ → Law
  | 0 => pureYes
  | n + 1 =>
      merge (edgeLaw (a n) (combLaw a n)) (leafLaw (pathProduct a (n + 1)))

def factor (x : ℝ) : ℝ := (1 - x ^ 2) / 4

/-- The selected correlations occur in order from the root toward the leaves. -/
def selected (a : ℕ → ℝ) : ℕ → List ℝ
  | 0 => []
  | 1 => []
  | n + 2 => pathProduct a (n + 1) :: selected a n

def gain : List ℝ → ℝ
  | [] => 1
  | x :: xs => 1 + factor x * gain xs

def defect (xs : List ℝ) : ℝ := 4 / 3 - gain xs

def Valid (xs : List ℝ) : Prop := ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1

def geometric (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + q * geometric q n

/-- A missing selected depth has correlation one; it cannot support saturation. -/
def coord : List ℝ → ℕ → ℝ
  | [], _ => 1
  | x :: _, 0 => x
  | _ :: xs, j + 1 => coord xs j

def energy : List ℝ → ℝ
  | [] => 0
  | x :: xs => x ^ 2 + energy xs / 4

def prefixEnergy (xs : List ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => coord xs j ^ 2 + prefixEnergy xs (j + 1) m / 4

/-- The usual epsilon definition of convergence to zero, with absolute error. -/
def TendsZero (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n| < ε

def Saturates (s : ℕ → List ℝ) : Prop := TendsZero (fun n => defect (s n))

def Grows (r : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ r n

def majorityThree (a b c : FitchState) : FitchState := if a = b then a else c

/-- The true three-way star: parsimony is majority, not binary Fitch contraction. -/
def starThreeLaw (x : ℝ) (s : FitchState) : ℝ :=
  ∑ a ∈ binaryStates, ∑ b ∈ binaryStates, ∑ c ∈ binaryStates,
    if majorityThree a b c = s then leafLaw x a * leafLaw x b * leafLaw x c else 0

def balancedFourLaw (x : ℝ) : Law :=
  merge (merge (leafLaw x) (leafLaw x)) (merge (leafLaw x) (leafLaw x))

open FitchState
open scoped BigOperators

theorem pathProduct_exp («λ» : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    pathProduct (fun j => Real.exp (-«λ» * t j)) n =
      Real.exp (-«λ» * ∑ j ∈ Finset.range n, t j) := by
  induction n with
  | zero => simp [pathProduct]
  | succ n ih =>
      rw [pathProduct, ih, ← Real.exp_add, Finset.sum_range_succ]
      congr 1
      ring

theorem merge_pushforward (p q : Law) (s : FitchState) :
    merge p q s = pushforward p q s := by
  cases s <;> simp [merge, pushforward, states, fitch] <;> ring

theorem merge_total (p q : Law) : total (merge p q) = total p * total q := by
  simp only [total, merge]
  ring

theorem edge_total (a : ℝ) (p : Law) : total (edgeLaw a p) = total p := by
  simp only [total, edgeLaw, flip]
  ring

theorem edge_bias (a : ℝ) (p : Law) : bias (edgeLaw a p) = a * bias p := by
  simp only [bias, edgeLaw, flip]
  ring

theorem edge_ambiguity (a : ℝ) (p : Law) : ambiguity (edgeLaw a p) = ambiguity p := by
  simp only [ambiguity, edgeLaw, flip]
  ring

theorem merge_leaf_bias (p : Law) (x : ℝ) :
    bias (merge p (leafLaw x)) = (bias p + x * (total p + ambiguity p)) / 2 := by
  simp only [bias, total, ambiguity, merge, leafLaw]
  ring

theorem merge_leaf_ambiguity (p : Law) (x : ℝ) :
    ambiguity (merge p (leafLaw x)) = (total p - ambiguity p - x * bias p) / 2 := by
  simp only [bias, total, ambiguity, merge, leafLaw]
  ring

theorem accuracy_bias (p : Law) (hp : total p = 1) :
    accuracy p = (1 + bias p) / 2 := by
  simp only [total] at hp
  simp only [accuracy, bias]
  linarith

theorem collapsed_total (x : ℝ) (n : ℕ) : total (collapsedLaw x n) = 1 := by
  induction n with
  | zero => simp [collapsedLaw, total, leafLaw] <;> ring
  | succ n ih =>
      rw [collapsedLaw, merge_total, ih]
      simp [total, leafLaw] <;> ring

theorem comb_total (a : ℕ → ℝ) (n : ℕ) : total (combLaw a n) = 1 := by
  induction n with
  | zero => simp [combLaw, pureYes, total]
  | succ n ih =>
      rw [combLaw, merge_total, edge_total, ih]
      simp [total, leafLaw] <;> ring

theorem comb_bias_step (a : ℕ → ℝ) (n : ℕ) :
    bias (combLaw a (n + 1)) =
      (a n * bias (combLaw a n) + pathProduct a (n + 1) *
        (1 + ambiguity (combLaw a n))) / 2 := by
  rw [combLaw, merge_leaf_bias, edge_bias, edge_total, edge_ambiguity, comb_total]

theorem comb_ambiguity_step (a : ℕ → ℝ) (n : ℕ) :
    ambiguity (combLaw a (n + 1)) =
      (1 - ambiguity (combLaw a n) - pathProduct a (n + 1) * a n *
        bias (combLaw a n)) / 2 := by
  rw [combLaw, merge_leaf_ambiguity, edge_total, edge_ambiguity, edge_bias, comb_total]
  ring

/-- Zhang et al. (2010), Eq. (19), derived here from the literal finite-state law. -/
theorem comb_two_step (a : ℕ → ℝ) (n : ℕ) :
    bias (combLaw a (n + 2)) = pathProduct a (n + 2) +
      a (n + 1) * a n * factor (pathProduct a (n + 1)) * bias (combLaw a n) := by
  rw [show n + 2 = (n + 1) + 1 by omega, comb_bias_step,
      comb_bias_step, comb_ambiguity_step]
  simp only [pathProduct, factor]
  ring

theorem comb_factorization (a : ℕ → ℝ) (n : ℕ) :
    bias (combLaw a n) = pathProduct a n * gain (selected a n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [combLaw, pureYes, bias, pathProduct, selected, gain]
      | succ n =>
          cases n with
          | zero => simp [combLaw, pureYes, bias, edgeLaw, leafLaw, merge, flip,
                          pathProduct, selected, gain]; ring
          | succ k =>
              have hk := ih k (by omega)
              rw [show k + 1 + 1 = k + 2 by omega, comb_two_step, hk]
              simp only [selected, gain, pathProduct]
              ring

theorem comb_accuracy (a : ℕ → ℝ) (n : ℕ) :
    accuracy (combLaw a n) = (1 + pathProduct a n * gain (selected a n)) / 2 := by
  rw [accuracy_bias _ (comb_total a n), comb_factorization]

theorem collapsed_two_step (x : ℝ) (n : ℕ) :
    bias (collapsedLaw x (n + 2)) = x + factor x * bias (collapsedLaw x n) := by
  change bias (merge (merge (collapsedLaw x n) (leafLaw x)) (leafLaw x)) = _
  rw [merge_leaf_bias, merge_leaf_bias, merge_leaf_ambiguity, merge_total]
  simp only [collapsed_total]
  simp only [total, leafLaw]
  simp only [factor]
  ring

theorem collapsed_geometric (x : ℝ) (n : ℕ) :
    bias (collapsedLaw x n) = x * geometric (factor x) (n / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [collapsedLaw, bias, leafLaw, geometric]; ring
      | succ n =>
          cases n with
          | zero => simp [collapsedLaw, bias, leafLaw, merge, geometric]; ring
          | succ k =>
              have hk := ih k (by omega)
              have hd : (k + 2) / 2 = k / 2 + 1 := by omega
              rw [show k + 1 + 1 = k + 2 by omega, collapsed_two_step, hk, hd, geometric]
              ring

theorem geometric_mul (q : ℝ) (m : ℕ) :
    (1 - q) * geometric q m = 1 - q ^ (m + 1) := by
  induction m with
  | zero => simp [geometric]
  | succ m ih =>
      calc
        (1 - q) * geometric q (m + 1) =
            (1 - q) + q * ((1 - q) * geometric q m) := by
              rw [geometric]
              ring
        _ = (1 - q) + q * (1 - q ^ (m + 1)) := by rw [ih]
        _ = 1 - q ^ (m + 1 + 1) := by rw [pow_succ]; ring

theorem geometric_closed (x : ℝ) (m : ℕ) :
    geometric (factor x) m = 4 / (3 + x ^ 2) * (1 - factor x ^ (m + 1)) := by
  have h := geometric_mul (factor x) m
  have hd : 3 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg x]
  field_simp [hd]
  dsimp [factor] at h ⊢
  nlinarith [h]

theorem gain_replicate (x : ℝ) (m : ℕ) :
    gain (List.replicate m x) = geometric (factor x) m := by
  induction m with
  | zero => simp [gain, geometric]
  | succ m ih => simp [List.replicate_succ, gain, geometric, ih]

theorem collapsed_accuracy_closed (x : ℝ) (n : ℕ) :
    accuracy (collapsedLaw x n) =
      1 / 2 + 2 * x / (3 + x ^ 2) * (1 - factor x ^ (n / 2 + 1)) := by
  rw [accuracy_bias _ (collapsed_total x n), collapsed_geometric, geometric_closed]
  ring

theorem exact_error (x : ℝ) (n : ℕ) :
    (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) =
      2 * x * (x ^ 2 + 3 * factor x ^ (n / 2 + 1)) / (3 * (3 + x ^ 2)) := by
  rw [collapsed_accuracy_closed]
  have hd : 3 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg x]
  field_simp [hd]
  ring

theorem hard_star_three_gap (x : ℝ) :
    accuracy (starThreeLaw x) - accuracy (collapsedLaw x 2) = x * (1 - x ^ 2) / 8 := by
  simp [starThreeLaw, majorityThree, binaryStates, accuracy, collapsedLaw,
        merge, leafLaw]
  ring

theorem hard_star_three_strict (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    accuracy (collapsedLaw x 2) < accuracy (starThreeLaw x) := by
  have hxx : x ^ 2 < 1 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have hpos : 0 < x * (1 - x ^ 2) / 8 := by positivity
  linarith [hard_star_three_gap x]

theorem binary_resolution_gap (x : ℝ) :
    accuracy (balancedFourLaw x) - accuracy (collapsedLaw x 3) =
      x * (1 - x ^ 2) / 8 := by
  simp [balancedFourLaw, accuracy, collapsedLaw, merge, leafLaw]
  ring

theorem valid_nil : Valid [] := by simp [Valid]

theorem valid_cons {x : ℝ} {xs : List ℝ} (h : Valid (x :: xs)) :
    (0 ≤ x ∧ x ≤ 1) ∧ Valid xs := by
  simpa [Valid] using h

theorem replicate_valid (x : ℝ) (m : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Valid (List.replicate m x) := by
  induction m with
  | zero => exact valid_nil
  | succ m ih => simpa [List.replicate_succ, Valid] using And.intro (And.intro h0 h1) ih

theorem factor_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ factor x ∧ factor x ≤ 1 / 4 := by
  have hsq : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  dsimp [factor]
  constructor <;> nlinarith [sq_nonneg x]

theorem gain_bounds (xs : List ℝ) (h : Valid xs) : 1 ≤ gain xs ∧ gain xs ≤ 4 / 3 := by
  induction xs with
  | nil => norm_num [gain]
  | cons x xs ih =>
      obtain ⟨hx, ht⟩ := valid_cons h
      obtain ⟨hl, hu⟩ := ih ht
      obtain ⟨hq0, hq1⟩ := factor_bounds x hx.1 hx.2
      have hp0 : 0 ≤ factor x * gain xs := mul_nonneg hq0 (by linarith)
      have hp1 := mul_le_mul hq1 hu (by linarith : 0 ≤ gain xs) (by norm_num : (0:ℝ) ≤ 1/4)
      simp only [gain]
      constructor <;> nlinarith

theorem defect_bounds (xs : List ℝ) (h : Valid xs) :
    0 ≤ defect xs ∧ defect xs ≤ 1 / 3 := by
  have hg := gain_bounds xs h
  dsimp [defect]
  constructor <;> linarith

theorem defect_step (x : ℝ) (xs : List ℝ) :
    defect (x :: xs) = defect xs / 4 + x ^ 2 * gain xs / 4 := by
  simp only [defect, gain, factor]
  ring

theorem selected_length (a : ℕ → ℝ) (n : ℕ) : (selected a n).length = n / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [selected]
      | succ n =>
          cases n with
          | zero => simp [selected]
          | succ k =>
              have hk := ih k (by omega)
              simp only [selected, List.length_cons, hk]
              omega

theorem pathProduct_bounds (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) :
    0 ≤ pathProduct a n ∧ pathProduct a n ≤ 1 := by
  induction n with
  | zero => norm_num [pathProduct]
  | succ n ih =>
      simp only [pathProduct]
      constructor
      · exact mul_nonneg (ha n).1 ih.1
      · nlinarith [mul_nonneg (sub_nonneg.mpr (ha n).2) ih.1]

theorem selected_valid (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) :
    Valid (selected a n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => exact valid_nil
      | succ n =>
          cases n with
          | zero => exact valid_nil
          | succ k =>
              have hk := ih k (by omega)
              have hp := pathProduct_bounds a ha (k + 1)
              simpa [selected, Valid] using And.intro hp hk

/-- Sharp geometric weighting of every selected internal correlation. -/
theorem defect_energy (xs : List ℝ) (h : Valid xs) :
    (1 / 4 : ℝ) ^ xs.length / 3 + energy xs / 4 ≤ defect xs ∧
    defect xs ≤ (1 / 4 : ℝ) ^ xs.length / 3 + energy xs / 3 := by
  induction xs with
  | nil => norm_num [gain, defect, energy]
  | cons x xs ih =>
      obtain ⟨hx, ht⟩ := valid_cons h
      obtain ⟨hil, hiu⟩ := ih ht
      obtain ⟨hgl, hgu⟩ := gain_bounds xs ht
      have hl := mul_le_mul_of_nonneg_left hgl (sq_nonneg x)
      have hu := mul_le_mul_of_nonneg_left hgu (sq_nonneg x)
      rw [defect_step]
      simp only [List.length_cons, energy, pow_succ]
      constructor <;> nlinarith

theorem coord_tail (xs : List ℝ) (j : ℕ) : coord xs.tail j = coord xs (j + 1) := by
  cases xs <;> simp [coord]

theorem prefix_tail (xs : List ℝ) (j m : ℕ) :
    prefixEnergy xs.tail j m = prefixEnergy xs (j + 1) m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp only [prefixEnergy, coord_tail, ih]

theorem valid_tail (xs : List ℝ) (h : Valid xs) : Valid xs.tail := by
  cases xs with
  | nil => exact h
  | cons x xs => exact (valid_cons h).2

theorem defect_tail_step (xs : List ℝ) (h : Valid xs) :
    defect xs ≤ defect xs.tail / 4 + coord xs 0 ^ 2 / 3 := by
  cases xs with
  | nil => norm_num [defect, gain, coord]
  | cons x xs =>
      have hu := (gain_bounds xs (valid_cons h).2).2
      have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg x)
      simp only [List.tail_cons, coord, defect_step]
      nlinarith

theorem prefix_bound (xs : List ℝ) (h : Valid xs) (m : ℕ) :
    defect xs ≤ (1 / 4 : ℝ) ^ m / 3 + prefixEnergy xs 0 m / 3 := by
  induction m generalizing xs with
  | zero => simpa [prefixEnergy] using (defect_bounds xs h).2
  | succ m ih =>
      have hi := ih xs.tail (valid_tail xs h)
      have hs := defect_tail_step xs h
      rw [prefix_tail] at hi
      simp only [prefixEnergy, pow_succ]
      nlinarith

theorem coord_defect (xs : List ℝ) (h : Valid xs) (j : ℕ) :
    coord xs j ^ 2 ≤ (4 : ℝ) ^ (j + 1) * defect xs := by
  induction j generalizing xs with
  | zero =>
      cases xs with
      | nil => norm_num [coord, defect, gain]
      | cons x xs =>
          have hb := gain_bounds xs (valid_cons h).2
          have hd := (defect_bounds xs (valid_cons h).2).1
          have hm := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg x)
          simp only [coord, pow_one, defect_step]
          nlinarith
  | succ j ih =>
      cases xs with
      | nil =>
          have hp : (1 : ℝ) ≤ 4 ^ (j + 1) := one_le_pow₀ (by norm_num)
          simp only [pow_succ] at hp
          simp only [coord, defect, gain, pow_succ]
          nlinarith
      | cons x xs =>
          have ht := (valid_cons h).2
          have hi := ih xs ht
          have hg := (gain_bounds xs ht).1
          have hm : 0 ≤ x ^ 2 * gain xs := mul_nonneg (sq_nonneg x) (by linarith)
          have hp : 0 ≤ (4 : ℝ) ^ (j + 1) := by positivity
          have he : defect xs ≤ 4 * defect (x :: xs) := by rw [defect_step]; nlinarith
          have hh := mul_le_mul_of_nonneg_left he hp
          simp only [pow_succ] at hi hh
          simp only [coord, pow_succ]
          nlinarith

theorem gain_le_constant (xs : List ℝ) (x : ℝ) (h : Valid xs)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hl : ∀ u ∈ xs, x ≤ u) :
    gain xs ≤ gain (List.replicate xs.length x) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
      obtain ⟨hu, ht⟩ := valid_cons h
      have hux : x ≤ u := hl u (by simp)
      have hlt : ∀ v ∈ xs, x ≤ v := by intro v hv; exact hl v (by simp [hv])
      have hi := ih ht hlt
      have hq0 := (factor_bounds u hu.1 hu.2).1
      have hq : factor u ≤ factor x := by
        have hm := mul_nonneg (sub_nonneg.mpr hux) (show 0 ≤ u + x by linarith)
        dsimp [factor]; nlinarith
      have hg := (gain_bounds xs ht).1
      have hgc := (gain_bounds (List.replicate xs.length x) (replicate_valid x _ hx0 hx1)).1
      have h1 := mul_le_mul_of_nonneg_left hi hq0
      have h2 := mul_le_mul_of_nonneg_right hq (show 0 ≤ gain (List.replicate xs.length x) by linarith)
      simp only [List.length_cons, List.replicate_succ, gain]
      linarith

theorem gain_ge_constant (xs : List ℝ) (y : ℝ) (h : Valid xs)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu : ∀ u ∈ xs, u ≤ y) :
    gain (List.replicate xs.length y) ≤ gain xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
      obtain ⟨hx, ht⟩ := valid_cons h
      have huy := hu u (by simp)
      have hut : ∀ v ∈ xs, v ≤ y := by intro v hv; exact hu v (by simp [hv])
      have hi := ih ht hut
      have hq0 := (factor_bounds y hy0 hy1).1
      have hq : factor y ≤ factor u := by
        have hm := mul_nonneg (sub_nonneg.mpr huy) (show 0 ≤ y + u by linarith)
        dsimp [factor]; nlinarith
      have hg := (gain_bounds xs ht).1
      have h1 := mul_le_mul_of_nonneg_left hi hq0
      have h2 := mul_le_mul_of_nonneg_right hq (show 0 ≤ gain xs by linarith)
      simp only [List.length_cons, List.replicate_succ, gain]
      linarith

theorem gain_minimum_iff (x : ℝ) (xs : List ℝ) (h : Valid (x :: xs)) :
    gain (x :: xs) = 1 ↔ x = 1 := by
  obtain ⟨hx, ht⟩ := valid_cons h
  have hg := (gain_bounds xs ht).1
  have hq0 := (factor_bounds x hx.1 hx.2).1
  constructor
  · intro he
    have hm : factor x * gain xs = 0 := by dsimp [gain] at he; linarith
    have hq : factor x = 0 := by
      rcases mul_eq_zero.mp hm with hq | hg0
      · exact hq
      · linarith
    dsimp [factor] at hq
    have hp : (1 - x) * (1 + x) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp <;> linarith
  · intro he; subst x; norm_num [gain, factor]

theorem gain_maximum_iff (xs : List ℝ) (x : ℝ) (h : Valid xs)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hl : ∀ u ∈ xs, x ≤ u) :
    gain xs = gain (List.replicate xs.length x) ↔ ∀ u ∈ xs, u = x := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
      obtain ⟨hu, ht⟩ := valid_cons h
      have hux : x ≤ u := hl u (by simp)
      have hlt : ∀ v ∈ xs, x ≤ v := by intro v hv; exact hl v (by simp [hv])
      have hi := ih ht hlt
      have htail := gain_le_constant xs x ht hx0 hx1.le hlt
      have hgb := (gain_bounds xs ht).1
      have hq : factor u ≤ factor x := by
        have hm := mul_nonneg (sub_nonneg.mpr hux) (show 0 ≤ u + x by linarith)
        dsimp [factor]; nlinarith
      have hxp : 0 < factor x := by
        dsimp [factor]
        have : x ^ 2 < 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1.le)]
        positivity
      constructor
      · intro he
        simp only [List.length_cons, List.replicate_succ, gain] at he
        have ht0 : 0 ≤ factor x * (gain (List.replicate xs.length x) - gain xs) :=
          mul_nonneg hxp.le (sub_nonneg.mpr htail)
        have hd0 : 0 ≤ (factor x - factor u) * gain xs :=
          mul_nonneg (sub_nonneg.mpr hq) (by linarith)
        have hprod : (factor x - factor u) * gain xs = 0 := by nlinarith
        have hfac : factor u = factor x := by
          rcases mul_eq_zero.mp hprod with hprod | hprod <;> linarith
        have hue : u = x := by
          by_contra hne
          have hut : x < u := lt_of_le_of_ne hux (Ne.symm hne)
          have hm : 0 < (u - x) * (u + x) := mul_pos (sub_pos.mpr hut) (by linarith)
          dsimp [factor] at hfac
          nlinarith
        have hp : factor x * (gain xs - gain (List.replicate xs.length x)) = 0 := by
          rw [hfac] at he
          nlinarith
        have hte : gain xs = gain (List.replicate xs.length x) := by
          rcases mul_eq_zero.mp hp with hp | hp <;> linarith
        have htall := hi.mp hte
        intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · exact hv.trans hue
        · exact htall v hv
      · intro hall
        have hue : u = x := hall u (by simp)
        have htall : ∀ v ∈ xs, v = x := by intro v hv; exact hall v (by simp [hv])
        have hte := hi.mpr htall
        simp only [List.length_cons, List.replicate_succ, gain, hue, hte]

theorem power_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) : a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simpa only [pow_succ] using mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) m)

theorem constant_defect_bound (x : ℝ) (m : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    defect (List.replicate m x) ≤ 4 * x ^ 2 / 9 + 4 / 3 * (1 / 4 : ℝ) ^ (m + 1) := by
  have hq := factor_bounds x hx0 hx1
  have hp := power_mono hq.1 hq.2 (m + 1)
  have hd : 0 < 3 + x ^ 2 := by positivity
  have hid : defect (List.replicate m x) =
      4 * (x ^ 2 + 3 * factor x ^ (m + 1)) / (3 * (3 + x ^ 2)) := by
    rw [defect, gain_replicate, geometric_closed]
    field_simp [ne_of_gt hd]
    ring
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < 3 * (3 + x ^ 2))).2
  have hm0 : 0 ≤ (1 / 4 : ℝ) ^ (m + 1) * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
  nlinarith [sq_nonneg (x ^ 2)]

/-- Uniform in leaf number; a finite-duration speciation burst is a special case. -/
theorem burst_bound (xs : List ℝ) (y : ℝ) (h : Valid xs)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hu : ∀ u ∈ xs, u ≤ y) :
    0 ≤ defect xs ∧ defect xs ≤ 4 * y ^ 2 / 9 + 4 / 3 * (1 / 4 : ℝ) ^ (xs.length + 1) := by
  have hc := gain_ge_constant xs y h hy0 hy1 hu
  have hb := constant_defect_bound y xs.length hy0 hy1
  constructor
  · exact (defect_bounds xs h).1
  · dsimp [defect] at hb ⊢; linarith

theorem finite_error_bound (x : ℝ) (n : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) ∧
    (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) ≤
      2 * x ^ 3 / 9 + 2 * x / 3 * (1 / 4 : ℝ) ^ (n / 2 + 1) := by
  have hv := replicate_valid x (n / 2) hx0 hx1
  have h0 := (defect_bounds (List.replicate (n / 2) x) hv).1
  have hb := constant_defect_bound x (n / 2) hx0 hx1
  have hid : (1 / 2 + 2 * x / 3) - accuracy (collapsedLaw x n) =
      x / 2 * defect (List.replicate (n / 2) x) := by
    rw [accuracy_bias _ (collapsed_total x n), collapsed_geometric, defect, gain_replicate]
    ring
  rw [hid]
  constructor
  · exact mul_nonneg (by positivity) h0
  · have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ x / 2 by positivity)
    nlinarith

theorem tendsZero_zero : TendsZero (fun _ : ℕ => (0 : ℝ)) := by
  intro ε hε
  exact ⟨0, by intro n hn; simpa using hε⟩

theorem tendsZero_eventual_eq {f g : ℕ → ℝ} (hf : TendsZero f)
    (he : ∃ N, ∀ n ≥ N, g n = f n) : TendsZero g := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hf ε hε
  obtain ⟨N₂, h₂⟩ := he
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  rw [h₂ n (le_trans (le_max_right _ _) hn)]
  exact h₁ n (le_trans (le_max_left _ _) hn)

theorem tendsZero_add {f g : ℕ → ℝ} (hf : TendsZero f) (hg : TendsZero g) :
    TendsZero (fun n => f n + g n) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hfn := h₁ n (le_trans (le_max_left _ _) hn)
  have hgn := h₂ n (le_trans (le_max_right _ _) hn)
  have ht := abs_add_le (f n) (g n)
  linarith

theorem tendsZero_scale {f : ℕ → ℝ} (hf : TendsZero f) (c : ℝ) :
    TendsZero (fun n => c * f n) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨N, hN⟩ := hf (ε / (|c| + 1)) (div_pos hε hc)
  refine ⟨N, ?_⟩
  intro n hn
  have hh : |f n| * (|c| + 1) < ε := (lt_div_iff₀ hc).mp (hN n hn)
  rw [abs_mul]
  nlinarith [abs_nonneg (f n)]

theorem tendsZero_nonneg_sandwich {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hfg : ∀ n, f n ≤ g n) (hg : TendsZero g) : TendsZero f := by
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_of_nonneg (hf0 n)]
  exact lt_of_le_of_lt (le_trans (hfg n) (le_abs_self (g n))) (hN n hn)

/-- Elementary Archimedean proof of the geometric tail estimate, avoiding any
unstated interchange of two limits. -/
theorem quarter_power_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, (1 / 4 : ℝ) ^ m < ε := by
  have hb : ∀ m : ℕ, (1 / 4 : ℝ) ^ m * ((m : ℝ) + 1) ≤ 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hp : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
        have hn : 0 ≤ (m : ℝ) := by positivity
        simp only [pow_succ, Nat.cast_add, Nat.cast_one]
        nlinarith [mul_nonneg hp hn]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hp := hb m
  have hn : 0 ≤ (m : ℝ) := by positivity
  refine ⟨m, ?_⟩
  by_contra hnot
  have he : ε ≤ (1 / 4 : ℝ) ^ m := le_of_not_gt hnot
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ (m : ℝ) + 1 by positivity)
  nlinarith

theorem prefix_tendsZero (s : ℕ → List ℝ)
    (hs : ∀ j : ℕ, TendsZero (fun n => coord (s n) j ^ 2)) (j m : ℕ) :
    TendsZero (fun n => prefixEnergy (s n) j m) := by
  induction m generalizing j with
  | zero => exact tendsZero_zero
  | succ m ih =>
      have hp := tendsZero_add (hs j) (tendsZero_scale (ih (j + 1)) (1 / 4))
      simpa only [prefixEnergy, div_eq_mul_inv, one_div, mul_comm, one_mul, mul_one] using hp

/-- Complete saturation criterion, valid for arbitrary finite correlation rows.
Missing entries are one, so this single condition also forces row lengths to grow. -/
theorem saturation_iff (s : ℕ → List ℝ) (hv : ∀ n, Valid (s n)) :
    Saturates s ↔ ∀ j : ℕ, TendsZero (fun n => coord (s n) j ^ 2) := by
  constructor
  · intro hs j
    exact tendsZero_nonneg_sandwich (fun n => sq_nonneg _)
      (fun n => coord_defect (s n) (hv n) j)
      (tendsZero_scale hs (4 ^ (j + 1)))
  · intro hc ε hε
    obtain ⟨m, hm⟩ := quarter_power_small (3 * ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := prefix_tendsZero s hc 0 m (3 * ε / 2) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn
    rw [abs_of_nonneg (defect_bounds (s n) (hv n)).1]
    have hu := prefix_bound (s n) (hv n) m
    have hp := le_abs_self (prefixEnergy (s n) 0 m)
    have ht := hN n hn
    nlinarith

theorem coord_missing (xs : List ℝ) (j : ℕ) (hj : xs.length ≤ j) : coord xs j = 1 := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
      cases j with
      | zero => simp only [List.length_cons] at hj; omega
      | succ j =>
          exact ih j (by simp only [List.length_cons] at hj; omega)

theorem saturation_forces_growth (s : ℕ → List ℝ) (hv : ∀ n, Valid (s n))
    (hs : Saturates s) : Grows (fun n => (s n).length) := by
  intro k
  cases k with
  | zero => exact ⟨0, by intro n hn; exact Nat.zero_le _⟩
  | succ j =>
      obtain ⟨N, hN⟩ := (saturation_iff s hv).mp hs j (1 / 2) (by norm_num)
      refine ⟨N, ?_⟩
      intro n hn
      change j + 1 ≤ (s n).length
      by_contra hnot
      have hlen : (s n).length ≤ j := by omega
      have hh := hN n hn
      change |coord (s n) j ^ 2| < 1 / 2 at hh
      rw [coord_missing (s n) j hlen] at hh
      norm_num at hh

theorem replicate_coord (m j : ℕ) (x : ℝ) :
    coord (List.replicate m x) j = if j < m then x else 1 := by
  induction m generalizing j with
  | zero => simp [coord]
  | succ m ih =>
      cases j with
      | zero => simp [List.replicate_succ, coord]
      | succ j => simpa [List.replicate_succ, coord] using ih j

/-- Both scales are necessary, not merely one: leaf count and evolutionary depth. -/
theorem collapsed_joint_limit (r : ℕ → ℕ) (x : ℕ → ℝ)
    (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 1) :
    Saturates (fun n => List.replicate (r n) (x n)) ↔
      Grows r ∧ TendsZero (fun n => x n ^ 2) := by
  have hv : ∀ n, Valid (List.replicate (r n) (x n)) :=
    fun n => replicate_valid (x n) (r n) (hx n).1 (hx n).2
  constructor
  · intro hs
    have hg : Grows r := by
      simpa only [List.length_replicate] using saturation_forces_growth _ hv hs
    have hc := (saturation_iff _ hv).mp hs 0
    obtain ⟨N, hN⟩ := hg 1
    have he : ∃ N, ∀ n ≥ N,
        x n ^ 2 = coord (List.replicate (r n) (x n)) 0 ^ 2 := by
      refine ⟨N, ?_⟩
      intro n hn
      rw [replicate_coord, if_pos (by have := hN n hn; omega)]
    exact ⟨hg, tendsZero_eventual_eq hc he⟩
  · rintro ⟨hg, hxlim⟩
    apply (saturation_iff _ hv).mpr
    intro j
    obtain ⟨N, hN⟩ := hg (j + 1)
    apply tendsZero_eventual_eq hxlim
    refine ⟨N, ?_⟩
    intro n hn
    rw [replicate_coord, if_pos (by have := hN n hn; omega)]

end CombFitchChallenge
