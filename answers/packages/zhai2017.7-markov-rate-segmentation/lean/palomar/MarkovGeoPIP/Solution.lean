import Mathlib

namespace MarkovGeoPIPChallenge

-- BEGIN COPIED DEFINITIONS

open scoped BigOperators

universe u

abbrev Kernel (ι : Type*) := ι → ι → ℝ

def applyKernel {ι : Type*} [Fintype ι] (K : Kernel ι) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, K i j * v j

def iterateKernel {ι : Type*} [Fintype ι] (K : Kernel ι) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | r + 1 => applyKernel K (iterateKernel K v r)

def IsSubstochastic {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j ≤ q)

noncomputable def close {ι : Type*} [Fintype ι] (K : Kernel ι) (v : ι → ℝ)
    (i : ι) : ℝ := ∑' r : ℕ, iterateKernel K v r i

noncomputable def resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Kernel ι) (i j : ι) : ℝ := close K (fun a => if a = j then 1 else 0) i

noncomputable def countMoment {ι : Type*} [Fintype ι] (K : Kernel ι) (v : ι → ℝ)
    (i : ι) : ℝ := ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * iterateKernel K v r i

/-- A concrete word of `r` successive destination states. -/
def Words (ι : Type u) : ℕ → Type u
  | 0 => PUnit
  | r + 1 => ι × Words ι r

instance wordsFintype {ι : Type*} [Fintype ι] (r : ℕ) : Fintype (Words ι r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (Fintype (ι × Words ι r))

def wordList {ι : Type*} : (r : ℕ) → Words ι r → List ι
  | 0, _ => []
  | r + 1, w => w.1 :: wordList r w.2

def wordValue {ι : Type*} (K : Kernel ι) (v : ι → ℝ) :
    (r : ℕ) → ι → Words ι r → ℝ
  | 0, i, _ => v i
  | r + 1, i, w => K i w.1 * wordValue K v r w.1 w.2

def listValue {ι : Type*} (K : Kernel ι) (v : ι → ℝ) : ι → List ι → ℝ
  | i, [] => v i
  | i, j :: js => K i j * listValue K v j js

def endState {ι : Type*} : ι → List ι → ι
  | i, [] => i
  | _, j :: js => endState j js

abbrev BoundedWord (ι : Type*) [Fintype ι] := Σ r : Fin (Fintype.card ι), Words ι r.val

instance boundedWordNonempty {ι : Type*} [Fintype ι] [Nonempty ι] :
    Nonempty (BoundedWord ι) := ⟨⟨⟨0, Fintype.card_pos⟩, PUnit.unit⟩⟩

noncomputable def pathMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ) (i : ι) : ℝ := by
  classical
  let weights (w : BoundedWord ι) := wordValue K v w.1.val i w.2
  exact (Finset.univ.image weights).max' (Finset.univ_nonempty.image weights)

noncomputable def finiteMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) : ℝ := by
  classical
  exact (Finset.univ.image v).max' (Finset.univ_nonempty.image _)

/-- Finite Bellman maximum, stated as domination plus attainment. -/
def MaxEquation {ι : Type*} (K : Kernel ι) (v f : ι → ℝ) : Prop :=
  ∀ i, v i ≤ f i ∧ (∀ j, K i j * f j ≤ f i) ∧
    (f i = v i ∨ ∃ j, f i = K i j * f j)

abbrev Position (n : ℕ) := Fin (n + 1)
abbrev State (C : Type*) (n : ℕ) := Position n × C

/-- The normalized block-likelihood interface for one fixed alignment.
`block a i j` is zero below the diagonal; its diagonal is the empty mass.
The row bound follows from disjoint exact block observations under a block law.
-/
structure Model (C : Type*) [Fintype C] (n : ℕ) where
  rho : ℝ
  rho_pos : 0 < rho
  rho_le_one : rho ≤ 1
  transition : Kernel C
  transition_nonneg : ∀ a b, 0 ≤ transition a b
  transition_sum : ∀ a, ∑ b, transition a b = 1
  empty : C → ℝ
  block : C → Position n → Position n → ℝ
  block_nonneg : ∀ a i j, 0 ≤ block a i j
  block_lower : ∀ a i j, j < i → block a i j = 0
  block_diag : ∀ a i, block a i i = empty a
  block_sum_le : ∀ a i, ∑ j, block a i j ≤ 1

def Model.q {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) : ℝ := 1 - M.rho

/-- One block is emitted, and the geometric continuation decision succeeds. -/
def Model.kernel {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    Kernel (State C n) := fun x y =>
  M.q * M.block x.2 x.1 y.1 * M.transition x.2 y.2

/-- The last block is emitted and the geometric process terminates. -/
def Model.terminal {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (x : State C n) : ℝ := M.rho * M.block x.2 x.1 (Fin.last n)

def Model.emptyKernel {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) : Kernel C :=
  fun a b => M.q * M.empty a * M.transition a b

noncomputable def Model.suffix {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    State C n → ℝ := close M.kernel M.terminal

noncomputable def Model.likelihood {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (alpha : C → ℝ) : ℝ := ∑ a, alpha a * M.suffix (0, a)

noncomputable def Model.countSuffix {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) : State C n → ℝ := countMoment M.kernel M.terminal

noncomputable def Model.countNumerator {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (alpha : C → ℝ) : ℝ := ∑ a, alpha a * M.countSuffix (0, a)

noncomputable def Model.posteriorMean {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (alpha : C → ℝ) : ℝ := M.countNumerator alpha / M.likelihood alpha

/-- The right side once the current-position empty transitions are removed. -/
noncomputable def Model.visibleRhs {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) (i : Position n) (a : C) : ℝ :=
  M.terminal (i, a) +
    ∑ j : Position n, if i < j then
      M.q * M.block a i j * applyKernel M.transition (fun b => f (j, b)) a else 0

noncomputable def Model.visibleBest {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) (i : Position n) (a : C) : ℝ :=
  finiteMaximum (fun option : Option (State C n) => match option with
    | none => M.terminal (i, a)
    | some y => if i < y.1 then M.kernel (i, a) y * f y else 0)

/-- Exact category-labelled raw histories, with an explicit stopping factor.
The empty list has zero weight because GeoPIP has at least one block. -/
def rawWeight {C : Type*} (rho : ℝ) (A : Kernel C)
    (b : C → ℕ → ℕ → ℝ) : ℕ → List (C × ℕ) → ℝ
  | _, [] => 0
  | i, [(a, h)] => rho * b a i h
  | i, (a, h) :: (c, k) :: xs =>
      (1 - rho) * b a i h * A a c * rawWeight rho A b (i + h) ((c, k) :: xs)

def validTrace {C : Type*} {n : ℕ} : State C n → List (State C n) → Prop
  | _, [] => True
  | x, y :: ys => x.1 ≤ y.1 ∧ validTrace y ys

/-- Decode successive positions and categories into actual block lengths. -/
def traceBlocks {C : Type*} {n : ℕ} : State C n → List (State C n) → List (C × ℕ)
  | x, [] => [(x.2, n - x.1.val)]
  | x, y :: ys => (x.2, y.1.val - x.1.val) :: traceBlocks y ys

def endpointBlock {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (a : C) (i h : ℕ) : ℝ :=
  if hi : i ≤ n then
    if hj : i + h ≤ n then M.block a ⟨i, by omega⟩ ⟨i + h, by omega⟩ else 0
  else 0

/-- One-taxon PIP likelihood of an all-equal block; `p` is that letter's mass. -/
noncomputable def poissonBlock (nu p : ℝ) (h : ℕ) : ℝ :=
  Real.exp (-nu) * nu ^ h / (Nat.factorial h : ℝ) * p ^ h

noncomputable def exampleOne (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * poissonBlock (1 / 100) p 2

noncomputable def exampleTwo (p : ℝ) : ℝ :=
  (1 / 4 : ℝ) * poissonBlock (1 / 100) p 1 * poissonBlock (2 / 100) p 1

noncomputable def exampleBridge (p : ℝ) : ℝ :=
  (1 / 8 : ℝ) * poissonBlock (1 / 100) p 1 * poissonBlock (2 / 100) p 0 *
    poissonBlock (1 / 2) p 1

def exampleTransition (a b : Fin 3) : ℝ :=
  if b = (if a = 0 then 1 else 2) then 1 else 0

noncomputable def exampleNu (a : Fin 3) : ℝ := if a = 0 then 1 / 100 else if a = 1 then 2 / 100 else 1 / 2

noncomputable def exampleRaw (p : ℝ) : List (Fin 3 × ℕ) → ℝ
  | [] => 0
  | (a, h) :: xs => (if a = 0 then 1 else 0) *
      rawWeight (1 / 2) exampleTransition (fun b _ k => poissonBlock (exampleNu b) p k)
        0 ((a, h) :: xs)

-- END COPIED DEFINITIONS


open scoped BigOperators

theorem apply_add {ι : Type*} [Fintype ι] (K : Kernel ι) (v w : ι → ℝ) :
    applyKernel K (v + w) = applyKernel K v + applyKernel K w := by
  funext i
  simp [applyKernel, mul_add, Finset.sum_add_distrib]

theorem apply_sub {ι : Type*} [Fintype ι] (K : Kernel ι) (v w : ι → ℝ) :
    applyKernel K (v - w) = applyKernel K v - applyKernel K w := by
  funext i
  simp [applyKernel, mul_sub, Finset.sum_sub_distrib]

theorem apply_abs_bound {ι : Type*} [Fintype ι] (K : Kernel ι) (q D : ℝ)
    (hK : IsSubstochastic K q) (hD : 0 ≤ D) (v : ι → ℝ)
    (hv : ∀ i, |v i| ≤ D) (i : ι) : |applyKernel K v i| ≤ q * D := by
  calc
    |applyKernel K v i| ≤ ∑ j, |K i j * v j| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, K i j * |v j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (hK.1 i j)]
    _ ≤ ∑ j, K i j * D := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j) (hK.1 i j)
    _ = (∑ j, K i j) * D := by rw [Finset.sum_mul]
    _ ≤ q * D := mul_le_mul_of_nonneg_right (hK.2 i) hD

theorem iterate_abs_bound {ι : Type*} [Fintype ι] (K : Kernel ι) (q D : ℝ)
    (hK : IsSubstochastic K q) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ D) (r : ℕ) (i : ι) :
    |iterateKernel K v r i| ≤ q ^ r * D := by
  induction r generalizing i with
  | zero => simpa [iterateKernel] using hv i
  | succ r ih =>
      have h := apply_abs_bound K q (q ^ r * D) hK
        (mul_nonneg (pow_nonneg hq _) hD) (iterateKernel K v r) ih i
      simpa [iterateKernel, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

theorem iterate_summable {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (v : ι → ℝ) (i : ι) : Summable (fun r => iterateKernel K v r i) := by
  let D := ∑ j, |v j|
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : ∀ j, |v j| ≤ D := fun j =>
    Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ j)
  apply ((summable_geometric_of_lt_one hq0 hq1).mul_right D).of_norm_bounded
  intro r
  simpa only [Real.norm_eq_abs] using iterate_abs_bound K q D hK hq0 hD v hv r i

theorem close_equation {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    close K v = v + applyKernel K (close K v) := by
  funext i
  have hs := iterate_summable K q hK hq0 hq1 v i
  have htail : HasSum (fun r => applyKernel K (iterateKernel K v r) i)
      (applyKernel K (close K v) i) := by
    simpa [applyKernel, close] using
      (hasSum_sum (s := Finset.univ) (fun j _ =>
        (iterate_summable K q hK hq0 hq1 v j).hasSum.mul_left (K i j)))
  calc
    close K v i = iterateKernel K v 0 i + ∑' r, iterateKernel K v (r + 1) i :=
      hs.tsum_eq_zero_add
    _ = v i + applyKernel K (close K v) i := by
      simp only [iterateKernel]
      rw [htail.tsum_eq]

theorem fixed_point_unique {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq1 : q < 1) (v f g : ι → ℝ)
    (hf : f = v + applyKernel K f) (hg : g = v + applyKernel K g) : f = g := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi =>
      letI := hi
      exact funext fun i => isEmptyElim i
  | inr hi =>
      letI := hi
      let d := f - g
      have hd : d = applyKernel K d := by
        rw [apply_sub]
        funext i
        have hfi := congrFun hf i
        have hgi := congrFun hg i
        dsimp [d] at *
        linarith
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
        (fun i => |d i|) Finset.univ_nonempty
      have hb := apply_abs_bound K q |d j| hK (abs_nonneg _) d
        (fun i => hj i (Finset.mem_univ i)) j
      rw [← congrFun hd j] at hb
      have hz : |d j| = 0 := by nlinarith [abs_nonneg (d j)]
      funext i
      have hzi : |d i| = 0 := le_antisymm (by simpa [hz] using hj i (Finset.mem_univ i))
        (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hzi)

theorem close_unique {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (v f : ι → ℝ) (hf : f = v + applyKernel K f) : f = close K v :=
  fixed_point_unique K q hK hq1 v f (close K v) hf
    (close_equation K q hK hq0 hq1 v)

theorem iterate_word_sum {ι : Type*} [Fintype ι] (K : Kernel ι) (v : ι → ℝ)
    (r : ℕ) (i : ι) : iterateKernel K v r i = ∑ w : Words ι r, wordValue K v r i w := by
  induction r generalizing i with
  | zero =>
      change v i = ∑ _ : PUnit, v i
      simp
  | succ r ih =>
      change applyKernel K (iterateKernel K v r) i =
        ∑ w : ι × Words ι r, K i w.1 * wordValue K v r w.1 w.2
      simp only [applyKernel, ih, Fintype.sum_prod_type, Finset.mul_sum]

theorem word_list_value {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (r : ℕ) (i : ι) (w : Words ι r) :
    wordValue K v r i w = listValue K v i (wordList r w) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [wordValue, wordList, listValue, ih]

theorem wordList_length {ι : Type*} (r : ℕ) (w : Words ι r) : (wordList r w).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [wordList, ih]

theorem wordList_injective {ι : Type*} (r : ℕ) : Function.Injective (wordList (ι := ι) r) := by
  induction r with
  | zero =>
      intro x y _
      exact @Subsingleton.elim PUnit _ x y
  | succ r ih =>
      intro x y h
      have h' := List.cons.inj h
      exact Prod.ext h'.1 (ih h'.2)

theorem wordList_surjective {ι : Type*} (xs : List ι) :
    ∃ w : Words ι xs.length, wordList xs.length w = xs := by
  induction xs with
  | nil => exact ⟨PUnit.unit, rfl⟩
  | cons x xs ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨(x, w), by simp [wordList, hw]⟩

theorem resolvent_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Kernel ι) (q : ℝ) (hK : IsSubstochastic K q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    applyKernel (resolvent K) v = close K v := by
  apply close_unique K q hK hq0 hq1 v
  funext i
  have heq : ∀ j, resolvent K i j =
      (if i = j then 1 else 0) + ∑ a, K i a * resolvent K a j := by
    intro j
    exact congrFun (close_equation K q hK hq0 hq1 (fun a => if a = j then 1 else 0)) i
  change (∑ j, resolvent K i j * v j) =
    v i + ∑ a, K i a * ∑ j, resolvent K a j * v j
  calc
    ∑ j, resolvent K i j * v j =
        ∑ j, ((if i = j then 1 else 0) + ∑ a, K i a * resolvent K a j) * v j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [heq j]
    _ = v i + ∑ a, K i a * ∑ j, resolvent K a j * v j := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm

theorem resolvent_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Kernel ι) (q : ℝ) (hK : IsSubstochastic K q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (i j : ι) :
    resolvent K i j - ∑ a, K i a * resolvent K a j = (if i = j then 1 else 0) := by
  have h := congrFun (close_equation K q hK hq0 hq1
    (fun a => if a = j then 1 else 0)) i
  change resolvent K i j = (if i = j then 1 else 0) +
    ∑ a, K i a * resolvent K a j at h
  linarith



open scoped BigOperators

theorem Model.q_nonneg {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) : 0 ≤ M.q :=
  sub_nonneg.mpr M.rho_le_one

theorem Model.q_lt_one {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) : M.q < 1 := by
  dsimp [Model.q]
  linarith [M.rho_pos]

theorem Model.block_le_one {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (a : C) (i j : Position n) : M.block a i j ≤ 1 := by
  exact (Finset.single_le_sum (fun k _ => M.block_nonneg a i k)
    (Finset.mem_univ j)).trans (M.block_sum_le a i)

theorem Model.empty_bounds {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (a : C) : 0 ≤ M.empty a ∧ M.empty a ≤ 1 := by
  rw [← M.block_diag a (0 : Position n)]
  exact ⟨M.block_nonneg a 0 0, M.block_le_one a 0 0⟩

theorem Model.kernel_contracts {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    IsSubstochastic M.kernel M.q := by
  constructor
  · intro x y
    exact mul_nonneg (mul_nonneg M.q_nonneg (M.block_nonneg _ _ _))
      (M.transition_nonneg _ _)
  · intro x
    calc
      ∑ y, M.kernel x y = M.q * ∑ j, M.block x.2 x.1 j := by
        simp [Model.kernel, Fintype.sum_prod_type, ← Finset.mul_sum, M.transition_sum,
          mul_assoc]
      _ ≤ M.q := by
        simpa using mul_le_mul_of_nonneg_left (M.block_sum_le x.2 x.1) M.q_nonneg

theorem Model.emptyKernel_contracts {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    IsSubstochastic M.emptyKernel M.q := by
  constructor
  · intro a b
    exact mul_nonneg (mul_nonneg M.q_nonneg (M.empty_bounds a).1)
      (M.transition_nonneg a b)
  · intro a
    calc
      ∑ b, M.emptyKernel a b = M.q * M.empty a := by
        simp [Model.emptyKernel, ← Finset.mul_sum, M.transition_sum]
      _ ≤ M.q := by
        simpa using mul_le_mul_of_nonneg_left (M.empty_bounds a).2 M.q_nonneg

theorem Model.history_series_summable {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    Summable (fun r => ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w) := by
  simpa only [← iterate_word_sum] using
    iterate_summable M.kernel M.q M.kernel_contracts M.q_nonneg M.q_lt_one M.terminal x

theorem Model.suffix_is_history_sum {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    M.suffix x = ∑' r : ℕ,
      ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w := by
  simp only [Model.suffix, close, iterate_word_sum]

theorem Model.suffix_equation {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    M.suffix = M.terminal + applyKernel M.kernel M.suffix :=
  close_equation M.kernel M.q M.kernel_contracts M.q_nonneg M.q_lt_one M.terminal

theorem sum_upper_split {n : ℕ} (i : Position n) (f : Position n → ℝ)
    (hf : ∀ j, j < i → f j = 0) :
    ∑ j, f j = f i + ∑ j, if i < j then f j else 0 := by
  classical
  calc
    ∑ j, f j = ∑ j, ((if j = i then f i else 0) + (if i < j then f j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp [hf j hji, ne_of_lt hji, not_lt_of_ge hji.le]
      · simp
      · simp [ne_of_gt hij, hij]
    _ = f i + ∑ j, if i < j then f j else 0 := by simp [Finset.sum_add_distrib]

theorem Model.kernel_split {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) (i : Position n) (a : C) :
    applyKernel M.kernel f (i, a) =
      applyKernel M.emptyKernel (fun b => f (i, b)) a +
      ∑ j : Position n, if i < j then
        M.q * M.block a i j * applyKernel M.transition (fun b => f (j, b)) a else 0 := by
  classical
  have hsplit := sum_upper_split i
    (fun j => M.q * M.block a i j * applyKernel M.transition (fun b => f (j, b)) a)
    (by intro j hj; simp [M.block_lower a i j hj])
  calc
    applyKernel M.kernel f (i, a) =
        ∑ j : Position n,
          M.q * M.block a i j * applyKernel M.transition (fun b => f (j, b)) a := by
      simp [applyKernel, Model.kernel, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [hsplit, M.block_diag]
      simp [applyKernel, Model.emptyKernel, Finset.mul_sum, mul_assoc]

theorem Model.elimination_iff {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) :
    f = M.terminal + applyKernel M.kernel f ↔
      ∀ i : Position n, (fun a => f (i, a)) = close M.emptyKernel (M.visibleRhs f i) := by
  constructor
  · intro hf i
    apply close_unique M.emptyKernel M.q M.emptyKernel_contracts M.q_nonneg M.q_lt_one
    funext a
    have h := congrFun hf (i, a)
    simp only [Pi.add_apply] at h ⊢
    rw [M.kernel_split] at h
    simpa [Model.visibleRhs, add_assoc, add_comm, add_left_comm] using h
  · intro hf
    funext x
    rcases x with ⟨i, a⟩
    have h := congrFun (close_equation M.emptyKernel M.q M.emptyKernel_contracts
      M.q_nonneg M.q_lt_one (M.visibleRhs f i)) a
    rw [← hf i] at h
    simp only [Pi.add_apply] at h ⊢
    rw [M.kernel_split]
    simpa [Model.visibleRhs, add_assoc, add_comm, add_left_comm] using h

theorem Model.suffix_recurrence {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (i : Position n) :
    (fun a => M.suffix (i, a)) = close M.emptyKernel (M.visibleRhs M.suffix i) := by
  exact (M.elimination_iff M.suffix).mp M.suffix_equation i

theorem Model.recurrence_unique {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : ∀ i : Position n, (fun a => f (i, a)) = close M.emptyKernel (M.visibleRhs f i)) :
    f = M.suffix := by
  exact close_unique M.kernel M.q M.kernel_contracts M.q_nonneg M.q_lt_one
    M.terminal f ((M.elimination_iff f).mpr hf)

theorem Model.finite_matrix_recurrence {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => M.suffix (i, a)) =
      applyKernel (resolvent M.emptyKernel) (M.visibleRhs M.suffix i) := by
  rw [resolvent_apply M.emptyKernel M.q M.emptyKernel_contracts M.q_nonneg M.q_lt_one]
  exact M.suffix_recurrence i

theorem Model.final_position {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    (fun a => M.suffix (Fin.last n, a)) =
      close M.emptyKernel (fun a => M.rho * M.empty a) := by
  rw [M.suffix_recurrence]
  congr 1
  funext a
  have hl : ∀ j : Position n, ¬ Fin.last n < j := fun j => not_lt_of_ge (Fin.le_last j)
  simp [Model.visibleRhs, Model.terminal, M.block_diag, hl]

theorem Model.rho_one {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (hr : M.rho = 1) (alpha : C → ℝ) :
    M.likelihood alpha = ∑ a, alpha a * M.block a 0 (Fin.last n) := by
  have hq : M.q = 0 := by simp [Model.q, hr]
  have hs : M.suffix = M.terminal := by
    funext x
    simpa [Pi.add_apply, applyKernel, Model.kernel, hq] using congrFun M.suffix_equation x
  simp [Model.likelihood, hs, Model.terminal, hr]



open scoped BigOperators

theorem traceBlocks_length {C : Type*} {n : ℕ} (x : State C n) (xs : List (State C n)) :
    (traceBlocks x xs).length = xs.length + 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [traceBlocks, ih]

theorem traceBlocks_head_category {C : Type*} {n : ℕ}
    (x : State C n) (xs : List (State C n)) :
    ((traceBlocks x xs).map Prod.fst).head? = some x.2 := by
  cases xs <;> rfl

theorem traceBlocks_sum {C : Type*} {n : ℕ} (x : State C n) (xs : List (State C n))
    (hx : validTrace x xs) :
    ((traceBlocks x xs).map Prod.snd).sum = n - x.1.val := by
  induction xs generalizing x with
  | nil => simp [traceBlocks]
  | cons y ys ih =>
      have hxy : x.1.val ≤ y.1.val := hx.1
      have hy : y.1.val ≤ n := by omega
      simp only [traceBlocks, List.map_cons, List.sum_cons]
      rw [ih y hx.2]
      omega

theorem invalid_trace_weight_zero {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) (xs : List (State C n))
    (hx : ¬ validTrace x xs) : listValue M.kernel M.terminal x xs = 0 := by
  induction xs generalizing x with
  | nil => exact False.elim (hx trivial)
  | cons y ys ih =>
      by_cases hxy : x.1 ≤ y.1
      · have htail : ¬ validTrace y ys := fun h => hx ⟨hxy, h⟩
        simp [listValue, ih y htail]
      · have hyx : y.1 < x.1 := lt_of_not_ge hxy
        simp [listValue, Model.kernel, M.block_lower _ _ _ hyx]

theorem endpointBlock_eq {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (a : C) (i j : Position n) (hij : i ≤ j) :
    endpointBlock M a i.val (j.val - i.val) = M.block a i j := by
  have hi : i.val ≤ n := by omega
  have hj : j.val ≤ n := by omega
  have hsum : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  simp [endpointBlock, hi, hsum, hj]

theorem rawWeight_trace {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) (xs : List (State C n))
    (hx : validTrace x xs) :
    rawWeight M.rho M.transition (endpointBlock M) x.1.val (traceBlocks x xs) =
      listValue M.kernel M.terminal x xs := by
  induction xs generalizing x with
  | nil =>
      simpa [traceBlocks, rawWeight, listValue, Model.terminal] using
        congrArg (fun z => M.rho * z)
          (endpointBlock_eq M x.2 x.1 (Fin.last n) (Fin.le_last _))
  | cons y ys ih =>
      have hsum : x.1.val + (y.1.val - x.1.val) = y.1.val := Nat.add_sub_of_le hx.1
      have ht := ih y hx.2
      have hb := endpointBlock_eq M x.2 x.1 y.1 hx.1
      cases ys with
      | nil =>
          simp only [traceBlocks, rawWeight, listValue] at ht ⊢
          rw [hsum, hb, ht]
          rfl
      | cons z zs =>
          simp only [traceBlocks, rawWeight, listValue] at ht ⊢
          rw [hsum, hb, ht]
          rfl

theorem traceBlocks_injective {C : Type*} {n : ℕ} (x : State C n)
    (xs ys : List (State C n)) (hx : validTrace x xs) (hy : validTrace x ys)
    (heq : traceBlocks x xs = traceBlocks x ys) : xs = ys := by
  induction xs generalizing x ys with
  | nil =>
      have hl := congrArg List.length heq
      simp only [traceBlocks_length, List.length_nil] at hl
      exact (List.length_eq_zero_iff.mp (by omega)).symm
  | cons y xs ih =>
      cases ys with
      | nil =>
          have hl := congrArg List.length heq
          simp only [traceBlocks_length, List.length_cons, List.length_nil] at hl
          omega
      | cons z ys =>
          have hp := List.cons.inj heq
          have hlen := congrArg Prod.snd hp.1
          have hc := congrArg (fun l : List (C × ℕ) => (l.map Prod.fst).head?) hp.2
          rw [traceBlocks_head_category, traceBlocks_head_category] at hc
          have hcat : y.2 = z.2 := Option.some.inj hc
          have hpos : y.1.val = z.1.val := by
            have hxy : x.1.val ≤ y.1.val := hx.1
            have hxz : x.1.val ≤ z.1.val := hy.1
            dsimp at hlen
            omega
          have hyz : y = z := Prod.ext (Fin.ext hpos) hcat
          subst z
          exact congrArg (List.cons y) (ih y ys hx.2 hy.2 hp.2)

theorem raw_history_has_trace {C : Type*} {n : ℕ} (x : State C n)
    (blocks : List (C × ℕ)) (hne : blocks ≠ [])
    (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    ∃ xs : List (State C n), validTrace x xs ∧ traceBlocks x xs = blocks := by
  induction blocks generalizing x with
  | nil => exact False.elim (hne rfl)
  | cons block tail ih =>
      rcases block with ⟨a, h⟩
      have ha : a = x.2 := Option.some.inj hhead
      subst a
      cases tail with
      | nil =>
          have hh : h = n - x.1.val := by simpa using hsum
          exact ⟨[], trivial, by simp [traceBlocks, hh]⟩
      | cons next rest =>
          have hi : x.1.val ≤ n := Nat.lt_succ_iff.mp x.1.isLt
          change h + ((next :: rest).map Prod.snd).sum = n - x.1.val at hsum
          have hlen : x.1.val + h ≤ n := by omega
          let y : State C n := (⟨x.1.val + h, by omega⟩, next.1)
          have ht : ((next :: rest).map Prod.snd).sum = n - y.1.val := by
            change ((next :: rest).map Prod.snd).sum = n - (x.1.val + h)
            omega
          obtain ⟨ys, hvalid, hblocks⟩ := ih y (by simp) (by rfl) ht
          have hxy : x.1 ≤ y.1 := by
            change x.1.val ≤ x.1.val + h
            exact Nat.le_add_right _ _
          refine ⟨y :: ys, ⟨hxy, hvalid⟩, ?_⟩
          simp only [traceBlocks, hblocks]
          have hdiff : y.1.val - x.1.val = h := by
            change x.1.val + h - x.1.val = h
            omega
          rw [hdiff]

theorem raw_history_word_coordinates {C : Type*} {n : ℕ} (x : State C n)
    (blocks : List (C × ℕ)) (hne : blocks ≠ [])
    (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    ∃ r : ℕ, ∃ w : Words (State C n) r,
      validTrace x (wordList r w) ∧ traceBlocks x (wordList r w) = blocks ∧
      r + 1 = blocks.length := by
  obtain ⟨xs, hv, hb⟩ := raw_history_has_trace x blocks hne hhead hsum
  obtain ⟨w, hw⟩ := wordList_surjective xs
  refine ⟨xs.length, w, ?_, ?_, ?_⟩
  · simpa [hw] using hv
  · simpa [hw] using hb
  · rw [← hb, traceBlocks_length]



open scoped BigOperators

theorem countMoment_summable {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (v : ι → ℝ) (i : ι) :
    Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * iterateKernel K v r i) := by
  let D := ∑ j, |v j|
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : ∀ j, |v j| ≤ D := fun j =>
    Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ j)
  have hqnorm : ‖q‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hfirst : Summable (fun r : ℕ => (r : ℝ) * q ^ r) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hqnorm).summable
  have hgeom := summable_geometric_of_lt_one hq0 hq1
  have hbound : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * q ^ r * D) := by
    simpa [Nat.cast_add, Nat.cast_one, add_mul] using (hfirst.add hgeom).mul_right D
  apply hbound.of_norm_bounded
  intro r
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (iterate_abs_bound K q D hK hq0 hD v hv r i)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem countMoment_equation {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    countMoment K v = close K v + applyKernel K (countMoment K v) := by
  funext i
  have hs := iterate_summable K q hK hq0 hq1 v i
  have hm := countMoment_summable K q hK hq0 hq1 v i
  have hshift : Summable (fun r : ℕ => iterateKernel K v (r + 1) i) :=
    hs.comp_injective (i := fun r : ℕ => r + 1) (fun _ _ h => Nat.add_right_cancel h)
  have happly : HasSum
      (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * iterateKernel K v (r + 1) i)
      (applyKernel K (countMoment K v) i) := by
    have h := hasSum_sum (s := Finset.univ) (fun j _ =>
      (countMoment_summable K q hK hq0 hq1 v j).hasSum.mul_left (K i j))
    simpa [iterateKernel, applyKernel, countMoment, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_comm] using h
  have htail : HasSum
      (fun r : ℕ => ((r + 2 : ℕ) : ℝ) * iterateKernel K v (r + 1) i)
      (applyKernel K (countMoment K v) i + ∑' r : ℕ, iterateKernel K v (r + 1) i) := by
    convert happly.add hshift.hasSum using 1 <;> ext r <;> push_cast <;> ring
  have hzero := hs.tsum_eq_zero_add
  calc
    countMoment K v i = v i + ∑' r : ℕ,
        ((r + 2 : ℕ) : ℝ) * iterateKernel K v (r + 1) i := by
      simpa [countMoment, iterateKernel, Nat.add_assoc] using hm.tsum_eq_zero_add
    _ = v i + (applyKernel K (countMoment K v) i +
        ∑' r : ℕ, iterateKernel K v (r + 1) i) := by rw [htail.tsum_eq]
    _ = close K v i + applyKernel K (countMoment K v) i := by
      change close K v i = v i + ∑' r : ℕ, iterateKernel K v (r + 1) i at hzero
      linarith

theorem countMoment_solve {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    countMoment K v = close K (close K v) :=
  close_unique K q hK hq0 hq1 (close K v) (countMoment K v)
    (countMoment_equation K q hK hq0 hq1 v)

theorem Model.count_is_history_sum {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    M.countSuffix x = ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) *
      ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w := by
  exact tsum_congr (fun r => congrArg (fun v : ℝ => ((r + 1 : ℕ) : ℝ) * v)
    (iterate_word_sum M.kernel M.terminal r x))

theorem Model.count_recurrence {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => M.countSuffix (i, a)) = close M.emptyKernel (fun a =>
      M.suffix (i, a) + ∑ j : Position n, if i < j then
        M.q * M.block a i j * applyKernel M.transition (fun b => M.countSuffix (j, b)) a
      else 0) := by
  apply close_unique M.emptyKernel M.q M.emptyKernel_contracts M.q_nonneg M.q_lt_one
  funext a
  have h := congrFun (countMoment_equation M.kernel M.q M.kernel_contracts
    M.q_nonneg M.q_lt_one M.terminal) (i, a)
  change M.countSuffix (i, a) = M.suffix (i, a) + applyKernel M.kernel M.countSuffix (i, a) at h
  rw [M.kernel_split] at h
  simpa [add_assoc, add_comm, add_left_comm] using h

theorem Model.posterior_mean_path_formula {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (alpha : C → ℝ) :
    M.posteriorMean alpha =
      (∑ a, alpha a * (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) *
        ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r (0, a) w)) /
      (∑ a, alpha a * (∑' r : ℕ,
        ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r (0, a) w)) := by
  unfold Model.posteriorMean Model.countNumerator Model.likelihood
  refine congrArg₂ (· / ·) ?_ ?_
  · exact Finset.sum_congr rfl (fun a _ =>
      congrArg (alpha a * ·) (M.count_is_history_sum (0, a)))
  · exact Finset.sum_congr rfl (fun a _ =>
      congrArg (alpha a * ·) (M.suffix_is_history_sum (0, a)))



open scoped BigOperators

theorem listValue_nonneg {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hv : ∀ i, 0 ≤ v i) (i : ι) (xs : List ι) :
    0 ≤ listValue K v i xs := by
  induction xs generalizing i with
  | nil => exact hv i
  | cons j xs ih => exact mul_nonneg (hK i j) (ih j)

theorem listValue_le_one {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) (i : ι) (xs : List ι) :
    listValue K v i xs ≤ 1 := by
  induction xs generalizing i with
  | nil => exact hv1 i
  | cons j xs ih =>
      exact (mul_le_mul (hK1 i j) (ih j) (listValue_nonneg K v hK0 hv0 j xs)
        (by norm_num)).trans_eq (by norm_num)

theorem listValue_prefix_factor {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (i j : ι) (pre post : List ι) :
    listValue K v i (pre ++ j :: post) =
      listValue K (fun a => K a j) i pre * listValue K v j post := by
  induction pre generalizing i with
  | nil => rfl
  | cons a pre ih => simp [listValue, ih, mul_assoc]

theorem listValue_end {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (i : ι) (xs : List ι) :
    listValue K v i xs = listValue K (fun _ => 1) i xs * v (endState i xs) := by
  induction xs generalizing i with
  | nil => simp [listValue, endState]
  | cons j xs ih => simp [listValue, endState, ih, mul_assoc]

theorem remove_initial_cycle {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) (pre post : List ι) :
    listValue K v i (pre ++ i :: post) ≤ listValue K v i post := by
  rw [listValue_prefix_factor]
  have hc := listValue_le_one K (fun a => K a i) hK0 hK1
    (fun a => hK0 a i) (fun a => hK1 a i) i pre
  simpa using mul_le_mul_of_nonneg_right hc (listValue_nonneg K v hK0 hv i post)

theorem member_split {ι : Type*} (a : ι) (xs : List ι) (ha : a ∈ xs) :
    ∃ pre post : List ι, xs = pre ++ a :: post := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
      rcases List.mem_cons.mp ha with h | h
      · subst b
        exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, hp⟩ := ih h
        exact ⟨b :: pre, post, by simp [hp]⟩

/-- Every finite path has a no-worse simple representative with the same start.
Terminal values are nonnegative; edge weights lie in [0,1]. -/
theorem simple_path_dominates {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) (xs : List ι) :
    ∃ ys : List ι, (i :: ys).Nodup ∧ ys.length ≤ xs.length ∧
      (∀ a ∈ ys, a ∈ xs) ∧ listValue K v i xs ≤ listValue K v i ys := by
  classical
  suffices h : ∀ r : ℕ, ∀ (i : ι) (xs : List ι), xs.length = r →
      ∃ ys : List ι, (i :: ys).Nodup ∧ ys.length ≤ xs.length ∧
        (∀ a ∈ ys, a ∈ xs) ∧ listValue K v i xs ≤ listValue K v i ys by
    exact h xs.length i xs rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro i xs hr
      by_cases hi : i ∈ xs
      · obtain ⟨pre, post, hp⟩ := member_split i xs hi
        have hlen : post.length < r := by simp [hp] at hr; omega
        obtain ⟨ys, hn, hl, hm, hw⟩ := ih post.length hlen i post rfl
        refine ⟨ys, hn, ?_, ?_, ?_⟩
        · simp [hp]; omega
        · intro a ha
          rw [hp]
          exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem i (hm a ha)))
        · rw [hp]
          exact (remove_initial_cycle K v hK0 hK1 hv i pre post).trans hw
      · cases xs with
        | nil => exact ⟨[], by simp, le_rfl, by simp, le_rfl⟩
        | cons j tail =>
            have hlen : tail.length < r := by simp at hr; omega
            obtain ⟨ys, hn, hl, hm, hw⟩ := ih tail.length hlen j tail rfl
            have hin : i ∉ j :: ys := by
              intro hmem
              rcases List.mem_cons.mp hmem with h | h
              · exact hi (List.mem_cons.mpr (Or.inl h))
              · exact hi (List.mem_cons_of_mem j (hm i h))
            refine ⟨j :: ys, List.nodup_cons.mpr ⟨hin, hn⟩, ?_, ?_, ?_⟩
            · simpa using Nat.add_le_add_right hl 1
            · intro a ha
              rcases List.mem_cons.mp ha with h | h
              · exact List.mem_cons.mpr (Or.inl h)
              · exact List.mem_cons_of_mem j (hm a h)
            · exact mul_le_mul_of_nonneg_left hw (hK0 i j)

theorem bounded_word_le_maximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ) (i : ι) (w : BoundedWord ι) :
    wordValue K v w.1.val i w.2 ≤ pathMaximum K v i := by
  classical
  let weights (w : BoundedWord ι) := wordValue K v w.1.val i w.2
  exact Finset.le_max' (Finset.univ.image weights) _
    (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)

theorem pathMaximum_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ) (i : ι) :
    ∃ xs : List ι, xs.length < Fintype.card ι ∧ listValue K v i xs = pathMaximum K v i := by
  classical
  let weights (w : BoundedWord ι) := wordValue K v w.1.val i w.2
  have hm := Finset.max'_mem (Finset.univ.image weights)
    (Finset.univ_nonempty.image weights)
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
  refine ⟨wordList w.1.val w.2, ?_, ?_⟩
  · rw [wordList_length]
    exact w.1.isLt
  · rw [← word_list_value]
    exact hw

theorem all_paths_le_maximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) (xs : List ι) :
    listValue K v i xs ≤ pathMaximum K v i := by
  obtain ⟨ys, hn, _, _, hw⟩ := simple_path_dominates K v hK0 hK1 hv i xs
  have hlen : ys.length < Fintype.card ι := by
    have h := hn.length_le_card
    exact Nat.lt_iff_add_one_le.mpr (by simpa only [List.length_cons] using h)
  obtain ⟨w, hword⟩ := wordList_surjective ys
  let bw : BoundedWord ι := ⟨⟨ys.length, hlen⟩, w⟩
  calc
    listValue K v i xs ≤ listValue K v i ys := hw
    _ = wordValue K v ys.length i w := by rw [word_list_value, hword]
    _ ≤ pathMaximum K v i := bounded_word_le_maximum K v i bw

theorem max_closure_exact {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) :
    IsGreatest {z : ℝ | ∃ xs : List ι, z = listValue K v i xs} (pathMaximum K v i) := by
  constructor
  · obtain ⟨xs, _, hx⟩ := pathMaximum_attained K v i
    exact ⟨xs, hx.symm⟩
  · intro z hz
    obtain ⟨xs, rfl⟩ := hz
    exact all_paths_le_maximum K v hK0 hK1 hv i xs

theorem finiteMaximum_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (b : ℝ) : finiteMaximum v ≤ b ↔ ∀ i, v i ≤ b := by
  classical
  constructor
  · intro h i
    exact (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).trans h
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
      (Finset.max'_mem (Finset.univ.image v) (Finset.univ_nonempty.image _))
    change (Finset.univ.image v).max' (Finset.univ_nonempty.image v) ≤ b
    rw [← hi]
    exact h i

theorem le_finiteMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (i : ι) : v i ≤ finiteMaximum v :=
  (finiteMaximum_le_iff v (finiteMaximum v)).mp le_rfl i

theorem finiteMaximum_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) : ∃ i, finiteMaximum v = v i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image v) (Finset.univ_nonempty.image _))
  exact ⟨i, hi.symm⟩

theorem finiteMaximum_mul_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    finiteMaximum (fun i => c * v i) = c * finiteMaximum v := by
  apply le_antisymm
  · apply (finiteMaximum_le_iff _ _).mpr
    intro i
    exact mul_le_mul_of_nonneg_left (le_finiteMaximum v i) hc
  · obtain ⟨i, hi⟩ := finiteMaximum_attained v
    rw [hi]
    exact le_finiteMaximum _ i

theorem max_closure_matrix_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) :
    pathMaximum K v i = finiteMaximum (fun b =>
      pathMaximum K (fun a => if a = b then 1 else 0) i * v b) := by
  classical
  have hdelta : ∀ b a : ι, 0 ≤ (if a = b then (1 : ℝ) else 0) := by
    intro b a
    split_ifs <;> norm_num
  apply le_antisymm
  · obtain ⟨xs, _, hw⟩ := pathMaximum_attained K v i
    let b := endState i xs
    have hb := all_paths_le_maximum K (fun a => if a = b then 1 else 0)
      hK0 hK1 (hdelta b) i xs
    rw [listValue_end] at hb
    simp only [b, if_true, mul_one] at hb
    rw [← hw, listValue_end]
    exact (mul_le_mul_of_nonneg_right hb (hv b)).trans (le_finiteMaximum _ b)
  · obtain ⟨b, hb⟩ := finiteMaximum_attained (fun b =>
      pathMaximum K (fun a => if a = b then 1 else 0) i * v b)
    rw [hb]
    obtain ⟨xs, _, hw⟩ := pathMaximum_attained K (fun a => if a = b then 1 else 0) i
    by_cases hend : endState i xs = b
    · have hprod : listValue K (fun _ => 1) i xs =
          pathMaximum K (fun a => if a = b then 1 else 0) i := by
        rw [listValue_end K (fun a => if a = b then 1 else 0) i xs] at hw
        simpa only [hend, ite_true, mul_one] using hw
      have h := all_paths_le_maximum K v hK0 hK1 hv i xs
      rw [listValue_end K v i xs, hend, hprod] at h
      exact h
    · have hz : pathMaximum K (fun a => if a = b then 1 else 0) i = 0 := by
        rw [listValue_end K (fun a => if a = b then 1 else 0) i xs] at hw
        simpa only [if_neg hend, mul_zero] using hw.symm
      rw [hz, zero_mul]
      exact (hv i).trans (all_paths_le_maximum K v hK0 hK1 hv i [])

theorem pathMaximum_equation {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) : MaxEquation K v (pathMaximum K v) := by
  intro i
  have hsource : v i ≤ pathMaximum K v i :=
    all_paths_le_maximum K v hK0 hK1 hv i []
  have hedge : ∀ j, K i j * pathMaximum K v j ≤ pathMaximum K v i := by
    intro j
    obtain ⟨xs, _, hw⟩ := pathMaximum_attained K v j
    simpa only [listValue, hw] using all_paths_le_maximum K v hK0 hK1 hv i (j :: xs)
  refine ⟨hsource, hedge, ?_⟩
  obtain ⟨xs, _, hw⟩ := pathMaximum_attained K v i
  cases xs with
  | nil => exact Or.inl hw.symm
  | cons j tail =>
      apply Or.inr
      refine ⟨j, le_antisymm ?_ (hedge j)⟩
      rw [← hw]
      exact mul_le_mul_of_nonneg_left
        (all_paths_le_maximum K v hK0 hK1 hv j tail) (hK0 i j)

theorem max_solution_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (q : ℝ) (v f g : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hKq : ∀ i j, K i j ≤ q) (hq : q < 1)
    (hf : MaxEquation K v f) (hg0 : ∀ i, v i ≤ g i)
    (hgstep : ∀ i j, K i j * g j ≤ g i) : ∀ i, f i ≤ g i := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => f i - g i) Finset.univ_nonempty
  have hd : f j - g j ≤ 0 := by
    by_contra h
    have hpos : 0 < f j - g j := lt_of_not_ge h
    rcases (hf j).2.2 with hs | ⟨k, hk⟩
    · linarith [hg0 j]
    · have hdiff : f j - g j ≤ K j k * (f k - g k) := by
        have hlow := hgstep j k
        nlinarith
      have hb := mul_le_mul_of_nonneg_left (hj k (Finset.mem_univ k)) (hK0 j k)
      have hc := mul_le_mul_of_nonneg_right (hKq j k) hpos.le
      have hcontract := mul_lt_mul_of_pos_right hq hpos
      nlinarith [hcontract]
  intro i
  have h := hj i (Finset.mem_univ i)
  linarith

theorem max_equation_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (q : ℝ) (v f g : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hKq : ∀ i j, K i j ≤ q) (hq : q < 1)
    (hf : MaxEquation K v f) (hg : MaxEquation K v g) : f = g := by
  funext i
  exact le_antisymm
    (max_solution_le K q v f g hK0 hKq hq hf (fun a => (hg a).1)
      (fun a b => (hg a).2.1 b) i)
    (max_solution_le K q v g f hK0 hKq hq hg (fun a => (hf a).1)
      (fun a b => (hf a).2.1 b) i)

theorem substochastic_entry_le_one {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq : q ≤ 1) (i j : ι) : K i j ≤ 1 := by
  exact (Finset.single_le_sum (fun a _ => hK.1 i a) (Finset.mem_univ j)).trans
    ((hK.2 i).trans hq)

theorem Model.visibleBest_nonneg {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ) (i : Position n) (a : C) :
    0 ≤ M.visibleBest f i a := by
  have h := le_finiteMaximum
    (fun option : Option (State C n) => match option with
      | none => M.terminal (i, a)
      | some y => if i < y.1 then M.kernel (i, a) y * f y else 0) none
  exact (mul_nonneg M.rho_pos.le (M.block_nonneg a i (Fin.last n))).trans h

theorem Model.max_local_equation {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : MaxEquation M.kernel M.terminal f) (i : Position n) :
    MaxEquation M.emptyKernel (M.visibleBest f i) (fun a => f (i, a)) := by
  intro a
  have hnonneg : 0 ≤ f (i, a) :=
    (mul_nonneg M.rho_pos.le (M.block_nonneg a i (Fin.last n))).trans (hf (i, a)).1
  have hbest : M.visibleBest f i a ≤ f (i, a) := by
    apply (finiteMaximum_le_iff _ _).mpr
    intro option
    cases option with
    | none => exact (hf (i, a)).1
    | some y =>
        by_cases h : i < y.1
        · simpa [h] using (hf (i, a)).2.1 y
        · simpa [h] using hnonneg
  have hempty : ∀ b, M.emptyKernel a b * f (i, b) ≤ f (i, a) := by
    intro b
    simpa [Model.kernel, Model.emptyKernel, M.block_diag] using (hf (i, a)).2.1 (i, b)
  refine ⟨hbest, hempty, ?_⟩
  change f (i, a) = M.visibleBest f i a ∨
    ∃ b, f (i, a) = M.emptyKernel a b * f (i, b)
  rcases (hf (i, a)).2.2 with hs | ⟨⟨j, b⟩, hj⟩
  · apply Or.inl
    apply le_antisymm _ hbest
    rw [hs]
    exact le_finiteMaximum _ none
  · rcases lt_trichotomy j i with hji | rfl | hij
    · have hz : f (i, a) = 0 := by simpa [Model.kernel, M.block_lower a i j hji] using hj
      exact Or.inl (le_antisymm (by rw [hz]; exact M.visibleBest_nonneg f i a) hbest)
    · exact Or.inr ⟨b, by simpa [Model.kernel, Model.emptyKernel, M.block_diag] using hj⟩
    · apply Or.inl
      apply le_antisymm _ hbest
      rw [hj]
      have h := le_finiteMaximum
        (fun option : Option (State C n) => match option with
          | none => M.terminal (i, a)
          | some y => if i < y.1 then M.kernel (i, a) y * f y else 0) (some (j, b))
      change (if i < j then M.kernel (i, a) (j, b) * f (j, b) else 0) ≤
        M.visibleBest f i a at h
      rw [if_pos hij] at h
      exact h

theorem Model.map_recurrence {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => pathMaximum M.kernel M.terminal (i, a)) =
      pathMaximum M.emptyKernel (M.visibleBest (pathMaximum M.kernel M.terminal) i) := by
  let f := pathMaximum M.kernel M.terminal
  have hfull : MaxEquation M.kernel M.terminal f :=
    pathMaximum_equation M.kernel M.terminal M.kernel_contracts.1
      (substochastic_entry_le_one M.kernel M.q M.kernel_contracts M.q_lt_one.le)
      (fun x => mul_nonneg M.rho_pos.le (M.block_nonneg _ _ _))
  have hlocal := M.max_local_equation f hfull i
  have hclosed := pathMaximum_equation M.emptyKernel (M.visibleBest f i)
    M.emptyKernel_contracts.1
    (substochastic_entry_le_one M.emptyKernel M.q M.emptyKernel_contracts M.q_lt_one.le)
    (M.visibleBest_nonneg f i)
  apply max_equation_unique M.emptyKernel M.q (M.visibleBest f i) _ _
    M.emptyKernel_contracts.1 _ M.q_lt_one hlocal hclosed
  intro a b
  exact (Finset.single_le_sum (fun c _ => M.emptyKernel_contracts.1 a c)
    (Finset.mem_univ b)).trans (M.emptyKernel_contracts.2 a)

theorem Model.map_recurrence_unique {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : ∀ i : Position n, (fun a => f (i, a)) =
      pathMaximum M.emptyKernel (M.visibleBest f i)) :
    f = pathMaximum M.kernel M.terminal := by
  have h : ∀ r : ℕ, ∀ i : Position n, n - i.val = r →
      ∀ a, f (i, a) = pathMaximum M.kernel M.terminal (i, a) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
        intro i hi a
        have hrhs : M.visibleBest f i =
            M.visibleBest (pathMaximum M.kernel M.terminal) i := by
          funext b
          apply congrArg finiteMaximum
          funext option
          cases option with
          | none => rfl
          | some y =>
              by_cases hy : i < y.1
              · have hsmaller : n - y.1.val < r := by
                  have hyn : y.1.val ≤ n := by omega
                  have hiv : i.val < y.1.val := hy
                  omega
                simp only [if_pos hy]
                rw [ih (n - y.1.val) hsmaller y.1 rfl y.2]
              · simp only [if_neg hy]
        calc
          f (i, a) = pathMaximum M.emptyKernel (M.visibleBest f i) a := congrFun (hf i) a
          _ = pathMaximum M.emptyKernel
              (M.visibleBest (pathMaximum M.kernel M.terminal) i) a := by rw [hrhs]
          _ = pathMaximum M.kernel M.terminal (i, a) := (congrFun (M.map_recurrence i) a).symm
  funext x
  exact h (n - x.1.val) x.1 rfl x.2

theorem Model.map_history_attained {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (x : State C n)
    (hpos : 0 < pathMaximum M.kernel M.terminal x) :
    ∃ blocks : List (C × ℕ),
      blocks.length ≤ (n + 1) * Fintype.card C ∧
      (blocks.map Prod.snd).sum = n - x.1.val ∧
      rawWeight M.rho M.transition (endpointBlock M) x.1.val blocks =
        pathMaximum M.kernel M.terminal x := by
  obtain ⟨xs, hlen, hw⟩ := pathMaximum_attained M.kernel M.terminal x
  have hv : validTrace x xs := by
    by_contra h
    have hz := invalid_trace_weight_zero M x xs h
    rw [hw] at hz
    linarith
  refine ⟨traceBlocks x xs, ?_, traceBlocks_sum x xs hv, ?_⟩
  · rw [traceBlocks_length]
    have hc : Fintype.card (State C n) = (n + 1) * Fintype.card C := by
      simp [State, Position, Fintype.card_prod]
    rw [hc] at hlen
    omega
  · rw [rawWeight_trace M x xs hv, hw]

theorem Model.raw_history_le_map {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (x : State C n) (blocks : List (C × ℕ))
    (hne : blocks ≠ []) (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    rawWeight M.rho M.transition (endpointBlock M) x.1.val blocks ≤
      pathMaximum M.kernel M.terminal x := by
  obtain ⟨xs, hv, hb⟩ := raw_history_has_trace x blocks hne hhead hsum
  rw [← hb, rawWeight_trace M x xs hv]
  exact all_paths_le_maximum M.kernel M.terminal M.kernel_contracts.1
    (substochastic_entry_le_one M.kernel M.q M.kernel_contracts M.q_lt_one.le)
    (fun y => mul_nonneg M.rho_pos.le (M.block_nonneg _ _ _)) x xs



theorem bridge_one_identity (p : ℝ) :
    exampleBridge p = 25 * Real.exp (-(52 / 100 : ℝ)) * exampleOne p := by
  have he : Real.exp (-(13 / 25 : ℝ)) =
      Real.exp (-(1 / 50 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  unfold exampleBridge exampleOne poissonBlock
  norm_num [Nat.factorial]
  rw [he]
  ring

theorem bridge_two_identity (p : ℝ) :
    exampleBridge p = (25 / 2) * Real.exp (-(1 / 2 : ℝ)) * exampleTwo p := by
  unfold exampleBridge exampleTwo poissonBlock
  norm_num [Nat.factorial]
  ring

theorem bridge_strict_improvement (p : ℝ) (hp : 0 < p) :
    exampleOne p < exampleBridge p ∧ exampleTwo p < exampleBridge p := by
  have h1 : 0 < exampleOne p := by unfold exampleOne poissonBlock; positivity
  have h2 : 0 < exampleTwo p := by unfold exampleTwo poissonBlock; positivity
  have he1 := Real.add_one_le_exp (-(52 / 100 : ℝ))
  have he2 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  constructor
  · rw [bridge_one_identity]
    have hratio : 1 < 25 * Real.exp (-(52 / 100 : ℝ)) := by linarith
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio h1
  · rw [bridge_two_identity]
    have hratio : 1 < (25 / 2) * Real.exp (-(1 / 2 : ℝ)) := by linarith
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio h2

theorem positive_history_of_total_two {C : Type*} (xs : List (C × ℕ))
    (hpos : ∀ x ∈ xs, 0 < x.2) (hsum : (xs.map Prod.snd).sum = 2) :
    (∃ a, xs = [(a, 2)]) ∨ (∃ a b, xs = [(a, 1), (b, 1)]) := by
  cases xs with
  | nil => simp at hsum
  | cons x tail =>
      rcases x with ⟨a, h⟩
      have hh : 0 < h := hpos (a, h) (by simp)
      cases tail with
      | nil =>
          have hh2 : h = 2 := by simpa using hsum
          exact Or.inl ⟨a, by simp [hh2]⟩
      | cons y rest =>
          rcases y with ⟨b, k⟩
          have hk : 0 < k := hpos (b, k) (by simp)
          cases rest with
          | nil =>
              have hh1 : h = 1 := by simp at hsum; omega
              have hk1 : k = 1 := by simp at hsum; omega
              exact Or.inr ⟨a, b, by simp [hh1, hk1]⟩
          | cons z rest =>
              have hz : 0 < z.2 := hpos z (by simp)
              simp only [List.map_cons, List.sum_cons, Prod.snd] at hsum
              omega

theorem noempty_history_bound (p : ℝ) (hp : 0 < p) (xs : List (Fin 3 × ℕ))
    (hpos : ∀ x ∈ xs, 0 < x.2) (hsum : (xs.map Prod.snd).sum = 2) :
    exampleRaw p xs ≤ max (exampleOne p) (exampleTwo p) := by
  have hzero : 0 ≤ max (exampleOne p) (exampleTwo p) := by
    have h : 0 ≤ exampleOne p := by unfold exampleOne poissonBlock; positivity
    exact h.trans (le_max_left _ _)
  rcases positive_history_of_total_two xs hpos hsum with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · by_cases ha : a = 0
    · subst a
      simpa [exampleRaw, rawWeight, exampleNu, exampleOne] using
        le_max_left (exampleOne p) (exampleTwo p)
    · simpa [exampleRaw, ha] using hzero
  · by_cases ha : a = 0
    · subst a
      by_cases hb : b = 1
      · subst b
        have heq : exampleRaw p [(0, 1), (1, 1)] = exampleTwo p := by
          simp [exampleRaw, rawWeight, exampleTransition, exampleNu, exampleTwo]
          ring
        rw [heq]
        exact le_max_right _ _
      · simpa [exampleRaw, rawWeight, exampleTransition, hb] using hzero
    · simpa [exampleRaw, ha] using hzero

theorem example_bridge_weight (p : ℝ) :
    exampleRaw p [(0, 1), (1, 0), (2, 1)] = exampleBridge p := by
  simp [exampleRaw, rawWeight, exampleTransition, exampleNu, exampleBridge]
  ring

theorem empty_bridge_beats_all_emptyfree (p : ℝ) (hp : 0 < p)
    (xs : List (Fin 3 × ℕ)) (hpos : ∀ x ∈ xs, 0 < x.2)
    (hsum : (xs.map Prod.snd).sum = 2) :
    exampleRaw p xs < exampleRaw p [(0, 1), (1, 0), (2, 1)] := by
  rw [example_bridge_weight]
  exact (noempty_history_bound p hp xs hpos hsum).trans_lt
    (max_lt (bridge_strict_improvement p hp).1 (bridge_strict_improvement p hp).2)


end MarkovGeoPIPChallenge
