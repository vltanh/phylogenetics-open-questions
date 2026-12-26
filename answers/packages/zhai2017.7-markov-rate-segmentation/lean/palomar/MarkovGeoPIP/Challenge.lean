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

theorem iterate_word_sum {ι : Type*} [Fintype ι] (K : Kernel ι) (v : ι → ℝ)
    (r : ℕ) (i : ι) : iterateKernel K v r i = ∑ w : Words ι r, wordValue K v r i w := by
  sorry

theorem wordList_injective {ι : Type*} (r : ℕ) : Function.Injective (wordList (ι := ι) r) := by
  sorry

theorem wordList_surjective {ι : Type*} (xs : List ι) :
    ∃ w : Words ι xs.length, wordList xs.length w = xs := by
  sorry

theorem traceBlocks_sum {C : Type*} {n : ℕ} (x : State C n) (xs : List (State C n))
    (hx : validTrace x xs) :
    ((traceBlocks x xs).map Prod.snd).sum = n - x.1.val := by
  sorry

theorem traceBlocks_injective {C : Type*} {n : ℕ} (x : State C n)
    (xs ys : List (State C n)) (hx : validTrace x xs) (hy : validTrace x ys)
    (heq : traceBlocks x xs = traceBlocks x ys) : xs = ys := by
  sorry

theorem raw_history_has_trace {C : Type*} {n : ℕ} (x : State C n)
    (blocks : List (C × ℕ)) (hne : blocks ≠ [])
    (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    ∃ xs : List (State C n), validTrace x xs ∧ traceBlocks x xs = blocks := by
  sorry

theorem rawWeight_trace {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) (xs : List (State C n))
    (hx : validTrace x xs) :
    rawWeight M.rho M.transition (endpointBlock M) x.1.val (traceBlocks x xs) =
      listValue M.kernel M.terminal x xs := by
  sorry

theorem invalid_trace_weight_zero {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) (xs : List (State C n))
    (hx : ¬ validTrace x xs) : listValue M.kernel M.terminal x xs = 0 := by
  sorry

theorem Model.kernel_contracts {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    IsSubstochastic M.kernel M.q := by
  sorry

theorem Model.history_series_summable {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    Summable (fun r => ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w) := by
  sorry

theorem Model.suffix_is_history_sum {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    M.suffix x = ∑' r : ℕ,
      ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w := by
  sorry

theorem close_equation {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    close K v = v + applyKernel K (close K v) := by
  sorry

theorem fixed_point_unique {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq1 : q < 1) (v f g : ι → ℝ)
    (hf : f = v + applyKernel K f) (hg : g = v + applyKernel K g) : f = g := by
  sorry

theorem resolvent_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Kernel ι) (q : ℝ) (hK : IsSubstochastic K q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (i j : ι) :
    resolvent K i j - ∑ a, K i a * resolvent K a j = (if i = j then 1 else 0) := by
  sorry

theorem resolvent_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Kernel ι) (q : ℝ) (hK : IsSubstochastic K q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    applyKernel (resolvent K) v = close K v := by
  sorry

theorem Model.suffix_recurrence {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (i : Position n) :
    (fun a => M.suffix (i, a)) = close M.emptyKernel (M.visibleRhs M.suffix i) := by
  sorry

theorem Model.recurrence_unique {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : ∀ i : Position n, (fun a => f (i, a)) = close M.emptyKernel (M.visibleRhs f i)) :
    f = M.suffix := by
  sorry

theorem Model.finite_matrix_recurrence {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => M.suffix (i, a)) =
      applyKernel (resolvent M.emptyKernel) (M.visibleRhs M.suffix i) := by
  sorry

theorem Model.final_position {C : Type*} [Fintype C] {n : ℕ} (M : Model C n) :
    (fun a => M.suffix (Fin.last n, a)) =
      close M.emptyKernel (fun a => M.rho * M.empty a) := by
  sorry

theorem Model.rho_one {C : Type*} [Fintype C] {n : ℕ} (M : Model C n)
    (hr : M.rho = 1) (alpha : C → ℝ) :
    M.likelihood alpha = ∑ a, alpha a * M.block a 0 (Fin.last n) := by
  sorry

theorem countMoment_summable {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (v : ι → ℝ) (i : ι) :
    Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * iterateKernel K v r i) := by
  sorry

theorem Model.count_is_history_sum {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    M.countSuffix x = ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) *
      ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w := by
  sorry

theorem Model.count_recurrence {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => M.countSuffix (i, a)) = close M.emptyKernel (fun a =>
      M.suffix (i, a) + ∑ j : Position n, if i < j then
        M.q * M.block a i j * applyKernel M.transition (fun b => M.countSuffix (j, b)) a
      else 0) := by
  sorry

theorem Model.posterior_mean_path_formula {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (alpha : C → ℝ) :
    M.posteriorMean alpha =
      (∑ a, alpha a * (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) *
        ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r (0, a) w)) /
      (∑ a, alpha a * (∑' r : ℕ,
        ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r (0, a) w)) := by
  sorry

theorem simple_path_dominates {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) (xs : List ι) :
    ∃ ys : List ι, (i :: ys).Nodup ∧ ys.length ≤ xs.length ∧
      (∀ a ∈ ys, a ∈ xs) ∧ listValue K v i xs ≤ listValue K v i ys := by
  sorry

theorem max_closure_exact {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) :
    IsGreatest {z : ℝ | ∃ xs : List ι, z = listValue K v i xs} (pathMaximum K v i) := by
  sorry

theorem max_closure_matrix_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (K : Kernel ι) (v : ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i j, K i j ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (i : ι) :
    pathMaximum K v i = finiteMaximum (fun b =>
      pathMaximum K (fun a => if a = b then 1 else 0) i * v b) := by
  sorry

theorem finiteMaximum_mul_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    finiteMaximum (fun i => c * v i) = c * finiteMaximum v := by
  sorry

theorem Model.map_recurrence {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => pathMaximum M.kernel M.terminal (i, a)) =
      pathMaximum M.emptyKernel (M.visibleBest (pathMaximum M.kernel M.terminal) i) := by
  sorry

theorem Model.map_recurrence_unique {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (f : State C n → ℝ)
    (hf : ∀ i : Position n, (fun a => f (i, a)) =
      pathMaximum M.emptyKernel (M.visibleBest f i)) :
    f = pathMaximum M.kernel M.terminal := by
  sorry

theorem Model.map_history_attained {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (x : State C n)
    (hpos : 0 < pathMaximum M.kernel M.terminal x) :
    ∃ blocks : List (C × ℕ),
      blocks.length ≤ (n + 1) * Fintype.card C ∧
      (blocks.map Prod.snd).sum = n - x.1.val ∧
      rawWeight M.rho M.transition (endpointBlock M) x.1.val blocks =
        pathMaximum M.kernel M.terminal x := by
  sorry

theorem Model.raw_history_le_map {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    (M : Model C n) (x : State C n) (blocks : List (C × ℕ))
    (hne : blocks ≠ []) (hhead : (blocks.map Prod.fst).head? = some x.2)
    (hsum : (blocks.map Prod.snd).sum = n - x.1.val) :
    rawWeight M.rho M.transition (endpointBlock M) x.1.val blocks ≤
      pathMaximum M.kernel M.terminal x := by
  sorry

theorem bridge_one_identity (p : ℝ) :
    exampleBridge p = 25 * Real.exp (-(52 / 100 : ℝ)) * exampleOne p := by
  sorry

theorem bridge_two_identity (p : ℝ) :
    exampleBridge p = (25 / 2) * Real.exp (-(1 / 2 : ℝ)) * exampleTwo p := by
  sorry

theorem empty_bridge_beats_all_emptyfree (p : ℝ) (hp : 0 < p)
    (xs : List (Fin 3 × ℕ)) (hpos : ∀ x ∈ xs, 0 < x.2)
    (hsum : (xs.map Prod.snd).sum = 2) :
    exampleRaw p xs < exampleRaw p [(0, 1), (1, 0), (2, 1)] := by
  sorry

end MarkovGeoPIPChallenge
