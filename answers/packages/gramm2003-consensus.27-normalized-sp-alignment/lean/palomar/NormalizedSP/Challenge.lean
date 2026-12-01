import Mathlib

namespace NormalizedSPChallenge

def crossCost {R : Type*} (d : R → R → ℕ) (xs ys : List R) : ℕ :=
  (xs.map fun x => (ys.map (d x)).sum).sum

def pairCost {R : Type*} (d : R → R → ℕ) : List R → ℕ
  | [] => 0
  | x :: xs => (xs.map (d x)).sum + pairCost d xs

def discrete {A : Type*} [DecidableEq A] (a b : A) : ℕ := if a = b then 0 else 1

def columnCost {A : Type*} [DecidableEq A] (c : List A) : ℕ :=
  pairCost discrete c

def Nonconstant {A : Type*} (c : List A) : Prop :=
  ∃ x ∈ c, ∃ y ∈ c, x ≠ y

def hamming {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : ℕ := ∑ i, discrete (a i) (b i)

inductive Synchronized {R : Type*} : List (List R) → List R → Prop
  | nil : Synchronized [] []
  | cons {g : List R} {gs : List (List R)} {x : R} {ys : List R}
      (hx : x ∈ g) (hrest : Synchronized gs ys) :
      Synchronized (g :: gs) (List.replicate g.length x ++ ys)

def mass (ws : List ℕ) : ℕ := ws.sum

def interMass : List ℕ → ℕ
  | [] => 0
  | w :: ws => w * ws.sum + interMass ws

def expand {R : Type*} : List (ℕ × R) → List R
  | [] => []
  | (w, x) :: xs => List.replicate w x ++ expand xs

def weightedCost {R : Type*} (d : R → R → ℕ) : List (ℕ × R) → ℕ
  | [] => 0
  | (w, x) :: xs =>
      w * (xs.map fun z => z.1 * d x z.2).sum + weightedCost d xs

structure DriftStep where
  left : ℕ
  right : ℕ
  cost : ℕ

def drift (xs : List DriftStep) : ℤ :=
  (xs.map fun x => (x.left : ℤ) - x.right).sum

def traceCost (xs : List DriftStep) : ℕ := (xs.map DriftStep.cost).sum

def LegalStep (m : ℕ) (s : DriftStep) : Prop :=
  s.left ≤ 1 ∧ s.right ≤ 1 ∧ (s.left ≠ s.right → m - 1 ≤ s.cost)

def best (cap : ℕ) : List ℕ → ℕ
  | [] => cap
  | x :: xs => min x (best cap xs)

structure FiniteProblem (S : Type*) where
  terminal : S → Bool
  moves : S → List (ℕ × S)

def bellman {S : Type*} (P : FiniteProblem S) (cap : ℕ) : ℕ → S → ℕ
  | 0, s => if P.terminal s then 0 else cap
  | fuel + 1, s =>
      if P.terminal s then 0 else
      best cap ((P.moves s).map fun e => e.1 + bellman P cap fuel e.2)

inductive Path {S : Type*} (P : FiniteProblem S) : S → ℕ → ℕ → Prop
  | stop {s : S} (h : P.terminal s = true) : Path P s 0 0
  | step {s t : S} {c k n : ℕ} (hn : P.terminal s = false)
      (hmove : (c, t) ∈ P.moves s) (tail : Path P t k n) :
      Path P s (c + k) (n + 1)

def stateCount (n q B : ℕ) : ℕ := (n + 1) * (2 * B + 1) ^ (q - 1)

def transitionWork (n q B : ℕ) : ℕ :=
  stateCount n q B * (2 ^ q - 1) * (q * q)

def advances {A : Type*} : Option A → ℕ
  | none => 0
  | some _ => 1

def projectColumn {A : Type*} [DecidableEq A] {m : ℕ}
    (c : Fin m → Option A) (i j : Fin m) : DriftStep :=
  ⟨advances (c i), advances (c j), columnCost (List.ofFn c)⟩

def decodeRow {A : Type*} {n : ℕ} (r : Fin n → Option A) : List A :=
  (List.ofFn r).filterMap id

def Chosen {R : Type*} (groups : List (List R)) (ys : List (ℕ × R)) : Prop :=
  List.Forall₂ (fun g z => z.1 = g.length ∧ z.2 ∈ g) groups ys

def nextState {q : ℕ} (p : Fin q → ℕ) (mask : Fin q → Bool) : Fin q → ℕ :=
  fun i => p i + if mask i then 1 else 0

def inBand {q : ℕ} (B : ℕ) (p : Fin q → ℕ) : Prop :=
  ∀ i j, Int.natAbs ((p i : ℤ) - p j) ≤ B

def legalMask {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) : Prop :=
  (∃ i, mask i = true) ∧ ∀ i, mask i = true → p i < (words i).length

def maskColumn {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) : Fin q → Option A :=
  fun i => if mask i then (words i)[p i]? else none

def maskCost {A : Type*} [DecidableEq A] {q : ℕ} (weights : Fin q → ℕ)
    (words : Fin q → List A) (p : Fin q → ℕ) (mask : Fin q → Bool) : ℕ :=
  weightedCost discrete (List.ofFn fun i => (weights i, maskColumn words p mask i))

noncomputable def latticeProblem {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) : FiniteProblem (Fin q → ℕ) := by
  classical
  exact {
    terminal := fun p => decide (∀ i, p i = (words i).length)
    moves := fun p =>
      ((Finset.univ : Finset (Fin q → Bool)).toList.filter
        (fun mask => decide (legalMask words p mask ∧ allowed (nextState p mask)))).map
        (fun mask => (maskCost weights words p mask, nextState p mask))
  }

noncomputable def inputBandStates {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    Finset ((i : Fin (q + 1)) → Fin (lengths i + 1)) := by
  classical
  exact Finset.univ.filter (fun p => inBand B (fun i => (p i).val))

noncomputable def inputBandCode {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ)
    (p : inputBandStates lengths B) :
    Fin (lengths 0 + 1) × (Fin q → Fin (2 * B + 1)) := by
  classical
  have hb : inBand B (fun i => (p.val i).val) :=
    (Finset.mem_filter.mp p.property).2
  refine ⟨p.val 0, fun i => ⟨(p.val i.succ).val + B - (p.val 0).val, ?_⟩⟩
  have hu : ((p.val i.succ).val : ℤ) - (p.val 0).val ≤ B :=
    le_trans Int.le_natAbs (by exact_mod_cast hb i.succ 0)
  omega

def spellColumns {A : Type*} {q : ℕ} : List (Fin q → Option A) → Fin q → List A
  | [], _ => []
  | c :: cs, i => (c i).toList ++ spellColumns cs i

def columnWeight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) : ℕ :=
  weightedCost discrete (List.ofFn fun i => (weights i, c i))

def columnsWeight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) : List (Fin q → Option A) → ℕ
  | [] => 0
  | c :: cs => columnWeight weights c + columnsWeight weights cs

def columnMask {A : Type*} {q : ℕ} (c : Fin q → Option A) : Fin q → Bool :=
  fun i => (c i).isSome

def prefixState {A : Type*} {q : ℕ} (p : Fin q → ℕ)
    (cs : List (Fin q → Option A)) : Fin q → ℕ :=
  fun i => p i + (spellColumns cs i).length

def NonemptyColumns {A : Type*} {q : ℕ} (cs : List (Fin q → Option A)) : Prop :=
  ∀ c ∈ cs, ∃ i, c i ≠ none

def IsColumnAlignment {A : Type*} {q : ℕ}
    (words : Fin q → List A) (cs : List (Fin q → Option A)) : Prop :=
  NonemptyColumns cs ∧ ∀ i, spellColumns cs i = words i

def SourceSuffix {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (cs : List (Fin q → Option A)) : Prop :=
  ∀ i, p i ≤ (words i).length ∧ (words i).drop (p i) = spellColumns cs i

def AllowedPrefixes {A : Type*} {q : ℕ} (allowed : (Fin q → ℕ) → Prop)
    (p : Fin q → ℕ) (cs : List (Fin q → Option A)) : Prop :=
  ∀ pre post, cs = pre ++ post → allowed (prefixState p pre)

def totalWeight {q : ℕ} (weights : Fin q → ℕ) : ℕ := (List.ofFn weights).sum

def weightedProject {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) (i j : Fin q) : DriftStep :=
  ⟨advances (c i), advances (c j), columnWeight weights c⟩

def rowsToColumns {A : Type*} {q n : ℕ}
    (rows : Fin q → Fin n → Option A) : List (Fin q → Option A) :=
  List.ofFn (fun j => fun i => rows i j)

noncomputable def removeGapColumns {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) : List (Fin q → Option A) := by
  classical
  exact cs.filter (fun c => decide (∃ i, c i ≠ none))

def copyGroups {A : Type*} {q n : ℕ} (weights : Fin q → ℕ)
    (rows : (i : Fin q) → Fin (weights i) → Fin n → Option A) :
    List (List (Fin n → Option A)) := List.ofFn fun i => List.ofFn (rows i)

def OriginalFeasible {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (K : ℕ) : Prop :=
  ∃ n, ∃ rows : (i : Fin q) → Fin (weights i) → Fin n → Option A,
    (∀ i j, decodeRow (rows i j) = words i) ∧
      pairCost hamming (copyGroups weights rows).flatten ≤ K

section

variable {R : Type*} (d : R → R → ℕ)

theorem synchronize_one (hs : ∀ x y, d x y = d y x)
    (hz : ∀ x, d x x = 0) (pre g post : List R) (hne : g ≠ []) :
    ∃ x ∈ g, pairCost d (pre ++ List.replicate g.length x ++ post) ≤
      pairCost d (pre ++ g ++ post) := by
  sorry

theorem synchronize_all (hs : ∀ x y, d x y = d y x)
    (hz : ∀ x, d x x = 0) (groups : List (List R))
    (hne : ∀ g ∈ groups, g ≠ []) (pre : List R) :
    ∃ out, Synchronized groups out ∧
      pairCost d (pre ++ out) ≤ pairCost d (pre ++ groups.flatten) := by
  sorry

theorem synchronized_preserves_input {W : Type*} (decode : R → W)
    {groups : List (List R)} {out : List R} (h : Synchronized groups out)
    (hall : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decode x = decode y) :
    out.map decode = groups.flatten.map decode := by
  sorry

theorem hamming_eq_zero_iff {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : hamming a b = 0 ↔ a = b := by
  sorry

end

theorem compress_alignment {A : Type*} [DecidableEq A] {n : ℕ}
    (groups : List (List (Fin n → Option A)))
    (hne : ∀ g ∈ groups, g ≠ [])
    (hsame : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decodeRow x = decodeRow y) :
    ∃ ys : List (ℕ × (Fin n → Option A)),
      Chosen groups ys ∧
      (expand ys).map decodeRow = groups.flatten.map decodeRow ∧
      weightedCost hamming ys ≤ pairCost hamming groups.flatten := by
  sorry

theorem pairCost_perm {R : Type*} (d : R → R → ℕ)
    (hs : ∀ x y, d x y = d y x) {xs ys : List R} (h : xs.Perm ys) :
    pairCost d xs = pairCost d ys := by
  sorry

theorem weighted_expansion {R : Type*} (d : R → R → ℕ)
    (hz : ∀ x, d x x = 0) (ys : List (ℕ × R)) :
    pairCost d (expand ys) = weightedCost d ys := by
  sorry

theorem interclass_sharp_lower (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w) :
    (2 : ℤ) * interMass ws ≥
      ((ws.length : ℤ) - 1) * (2 * (ws.sum : ℤ) - ws.length) := by
  sorry

theorem interclass_linear_lower (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w)
    (hq : 2 ≤ ws.length) : ws.length * (ws.sum - 1) ≤ 2 * interMass ws := by
  sorry

theorem single_heavy_interMass (q a : ℕ) :
    2 * interMass ((a + 1) :: List.replicate q 1) =
      q * (2 * a + q + 1) := by
  sorry

theorem class_bound (q m K : ℕ) (hm : 2 ≤ m)
    (h : q * (m - 1) ≤ 2 * K) : q ≤ 2 * (K / (m - 1)) + 1 := by
  sorry

theorem compressed_alignment_class_bound {A : Type*} [DecidableEq A] {n : ℕ}
    (groups : List (List (Fin n → Option A))) (K : ℕ)
    (hne : ∀ g ∈ groups, g ≠ [])
    (hsame : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decodeRow x = decodeRow y)
    (hdiff : groups.Pairwise (fun g h => ∀ x ∈ g, ∀ y ∈ h, decodeRow x ≠ decodeRow y))
    (hq : 2 ≤ groups.length) (hcost : pairCost hamming groups.flatten ≤ K) :
    groups.length ≤ 2 * (K / ((groups.map List.length).sum - 1)) + 1 := by
  sorry

theorem nonconstant_column_lower {A : Type*} [DecidableEq A]
    (c : List A) (h : Nonconstant c) : c.length - 1 ≤ columnCost c := by
  sorry

theorem alignment_prefix_band {A : Type*} [DecidableEq A] {m : ℕ}
    (K : ℕ) (hm : 2 ≤ m) (pre post : List (Fin m → Option A))
    (hcost : ((pre ++ post).map fun c => columnCost (List.ofFn c)).sum ≤ K)
    (i j : Fin m) :
    (drift (pre.map fun c => projectColumn c i j)).natAbs ≤ K / (m - 1) := by
  sorry

theorem weighted_alignment_band {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i) (K : ℕ)
    (hm : 2 ≤ totalWeight weights) (cs : List (Fin q → Option A))
    (hcost : columnsWeight weights cs ≤ K) :
    AllowedPrefixes (inBand (K / (totalWeight weights - 1))) (fun _ => 0) cs := by
  sorry

theorem row_column_identity {A : Type*} [DecidableEq A] {n : ℕ}
    (rows : List (Fin n → A)) :
    pairCost hamming rows = ∑ j, columnCost (rows.map fun r => r j) := by
  sorry

theorem rows_to_columns_cost {A : Type*} [DecidableEq A] {q n : ℕ}
    (weights : Fin q → ℕ) (rows : Fin q → Fin n → Option A) :
    columnsWeight weights (rowsToColumns rows) =
      weightedCost hamming (List.ofFn fun i => (weights i, rows i)) := by
  sorry

theorem chosen_rows_column_alignment {A : Type*} [DecidableEq A] {n : ℕ}
    (ys : List (ℕ × (Fin n → Option A))) :
    ∃ cs : List (Fin ys.length → Option A),
      IsColumnAlignment (fun i => decodeRow (ys.get i).2) cs ∧
      columnsWeight (fun i => (ys.get i).1) cs = weightedCost hamming ys := by
  sorry

theorem columns_to_path {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) (cs : List (Fin q → Option A))
    (p : Fin q → ℕ) (hs : SourceSuffix words p cs)
    (hn : NonemptyColumns cs) (ha : AllowedPrefixes allowed p cs) :
    Path (latticeProblem weights words allowed) p (columnsWeight weights cs) cs.length := by
  sorry

theorem path_to_columns {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) {p : Fin q → ℕ} {cost len : ℕ}
    (hp : Path (latticeProblem weights words allowed) p cost len)
    (ha : allowed p) :
    ∃ cs : List (Fin q → Option A),
      SourceSuffix words p cs ∧ NonemptyColumns cs ∧
      AllowedPrefixes allowed p cs ∧ columnsWeight weights cs = cost ∧ cs.length = len := by
  sorry

theorem banded_alignment_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K : ℕ) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ cs : List (Fin q → Option A), IsColumnAlignment words cs ∧
        AllowedPrefixes (inBand B) (fun _ => 0) cs ∧ columnsWeight weights cs ≤ K := by
  sorry

theorem normalized_weighted_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ cs : List (Fin q → Option A),
        IsColumnAlignment words cs ∧ columnsWeight weights cs ≤ K := by
  sorry

theorem normalized_original_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      OriginalFeasible weights words K := by
  sorry

theorem normalized_original_value {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights)
    (K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      OriginalFeasible weights words k := by
  sorry

theorem banded_alignment_threshold {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      ∃ cs : List (Fin q → Option A), IsColumnAlignment words cs ∧
        AllowedPrefixes (inBand B) (fun _ => 0) cs ∧ columnsWeight weights cs ≤ k := by
  sorry

theorem normalized_original_threshold {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights)
    (K k : ℕ) (hk : k ≤ K) :
    bellman (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
        (K + 1) (∑ i, (words i).length) (fun _ => 0) ≤ k ↔
      OriginalFeasible weights words k := by
  sorry

theorem normalized_original_optimal_value {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hm : 2 ≤ totalWeight weights) (K : ℕ) :
    let v := bellman
      (latticeProblem weights words (inBand (K / (totalWeight weights - 1))))
      (K + 1) (∑ i, (words i).length) (fun _ => 0)
    v ≤ K → OriginalFeasible weights words v ∧
      ∀ k, OriginalFeasible weights words k → v ≤ k := by
  sorry

theorem original_class_count {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (hw : ∀ i, 0 < weights i) (hq : 2 ≤ q)
    (hdistinct : Function.Injective words) (K : ℕ)
    (hfeasible : OriginalFeasible weights words K) :
    q ≤ 2 * (K / (totalWeight weights - 1)) + 1 := by
  sorry

theorem odd_class_bound_tight (t : ℕ) (ht : 0 < t) :
    (t * (2 * t + 1)) / (2 * t) = t := by
  sorry

theorem bellman_correct {S : Type*} (P : FiniteProblem S) (cap fuel k : ℕ)
    (hk : k < cap) (s : S) :
    bellman P cap fuel s ≤ k ↔ ∃ c n, Path P s c n ∧ c ≤ k ∧ n ≤ fuel := by
  sorry

theorem lattice_path_fuel {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) {p : Fin q → ℕ} {c n : ℕ}
    (hp : Path (latticeProblem weights words allowed) p c n) :
    (∑ i, p i) + n ≤ ∑ i, (words i).length := by
  sorry

theorem state_count_as_card (n q B : ℕ) :
    Fintype.card (Fin (n + 1) × (Fin (q - 1) → Fin (2 * B + 1))) =
      stateCount n q B := by
  sorry

theorem work_bound_from_classes (n q B : ℕ) (hq : 1 ≤ q) (hb : q ≤ 2 * B + 1) :
    transitionWork n q B ≤
      (n + 1) * (2 * B + 1) ^ (2 * B) *
        2 ^ (2 * B + 1) * ((2 * B + 1) * (2 * B + 1)) := by
  sorry

theorem inputBandCode_injective {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    Function.Injective (inputBandCode lengths B) := by
  sorry

theorem input_band_state_count {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    (inputBandStates lengths B).card ≤ stateCount (lengths 0) (q + 1) B := by
  sorry

end NormalizedSPChallenge
