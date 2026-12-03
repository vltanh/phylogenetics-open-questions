import Mathlib

set_option autoImplicit false

namespace PolymerTemperingChallenge

open scoped BigOperators

abbrev Alignment (d : ℕ) := List (Finset (Fin d))

def LegalLengths {d : ℕ} (lengths : Fin d → ℕ) (path : Alignment d) : Prop :=
  (∀ col ∈ path, col.Nonempty) ∧
    ∀ row, (path.filter fun col => decide (row ∈ col)).length = lengths row

/-- Edits of a single column or two consecutive columns. -/
inductive ColumnEdit {d : ℕ} : Alignment d → Alignment d → Prop where
  | split (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [s] [{row}, s.erase row]
  | splitRev (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [s] [s.erase row, {row}]
  | merge (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [{row}, s.erase row] [s]
  | mergeRev (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [s.erase row, {row}] [s]
  | moveRight (s t : Finset (Fin d)) (row : Fin d) (hs : row ∈ s)
      (ht : row ∉ t) (hrest : (s.erase row).Nonempty) (ht' : t.Nonempty) :
      ColumnEdit [s, t] [s.erase row, insert row t]
  | moveLeft (s t : Finset (Fin d)) (row : Fin d) (hs : row ∉ s)
      (ht : row ∈ t) (hrest : (t.erase row).Nonempty) (hs' : s.Nonempty) :
      ColumnEdit [s, t] [insert row s, t.erase row]

def LocalEdit {d : ℕ} (x y : Alignment d) : Prop :=
  ∃ pre a b post, x = pre ++ a ++ post ∧ y = pre ++ b ++ post ∧ ColumnEdit a b

noncomputable def gibbsWeight {X : Type*} (cost : X → ℝ) (β : ℝ) (x : X) : ℝ :=
  Real.exp (-β * cost x)

noncomputable def gibbs {X : Type*} [Fintype X] (cost : X → ℝ) (β : ℝ)
    (x : X) : ℝ :=
  gibbsWeight cost β x / ∑ y, gibbsWeight cost β y

noncomputable def meanEnergy {X : Type*} [Fintype X] (cost : X → ℝ) (β : ℝ) : ℝ :=
  ∑ x, cost x * gibbs cost β x

noncomputable def swapAccept (β γ x y : ℝ) : ℝ :=
  min 1 (Real.exp ((γ - β) * (y - x)))

noncomputable def swapMean {X : Type*} [Fintype X] (cost : X → ℝ) (β γ : ℝ) : ℝ :=
  ∑ x, ∑ y, gibbs cost β x * gibbs cost γ y * swapAccept β γ (cost x) (cost y)

noncomputable def twoLawTV {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, |p x * q y - q x * p y|

def greedyGrid (eligible : ℕ → ℕ → Prop) (endpoint : ℕ) : List ℕ → Prop
  | [] => False
  | [_] => True
  | i :: j :: rest =>
    i < j ∧ j ≤ endpoint ∧ eligible i j ∧
      (∀ k, j < k → k ≤ endpoint → ¬ eligible i k) ∧
      greedyGrid eligible endpoint (j :: rest)

def feasibleGrid (eligible : ℕ → ℕ → Prop) (endpoint : ℕ) : List ℕ → Prop
  | [] => False
  | [_] => True
  | i :: j :: rest =>
    i < j ∧ j ≤ endpoint ∧ eligible i j ∧ feasibleGrid eligible endpoint (j :: rest)

def MeetsTarget {X : Type*} [Fintype X] (cost : X → ℝ) (target : ℝ) : List ℝ → Prop
  | [] => False
  | [_] => True
  | β :: γ :: rest =>
    β < γ ∧ target ≤ swapMean cost β γ ∧ MeetsTarget cost target (γ :: rest)

inductive Step where
  | h | v | d
  deriving DecidableEq, Fintype

inductive PairEdit : List Step → List Step → Prop where
  | splitH : PairEdit [.d] [.h, .v]
  | splitV : PairEdit [.d] [.v, .h]
  | mergeH : PairEdit [.h, .v] [.d]
  | mergeV : PairEdit [.v, .h] [.d]
  | moveH : PairEdit [.h, .d] [.d, .h]
  | moveHRev : PairEdit [.d, .h] [.h, .d]
  | moveV : PairEdit [.v, .d] [.d, .v]
  | moveVRev : PairEdit [.d, .v] [.v, .d]

def stepX : Step → ℕ
  | .h | .d => 1
  | .v => 0

def stepY : Step → ℕ
  | .v | .d => 1
  | .h => 0

def offsetX (p : List Step) : ℕ := (p.map stepX).sum
def offsetY (p : List Step) : ℕ := (p.map stepY).sum

noncomputable def boundedPaths : ℕ → Finset (List Step)
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun (a : Step) =>
      (boundedPaths n).image (List.cons a))

noncomputable def routes (n : ℕ) : Finset (List Step) :=
  (boundedPaths (6 * n)).filter fun p => offsetX p = 3 * n ∧ offsetY p = 3 * n

/-- Counts AA and WW on the specified words, from starting offsets i and j. -/
def registers (n i j : ℕ) : List Step → ℕ × ℕ
  | [] => (0, 0)
  | .h :: p => registers n (i + 1) j p
  | .v :: p => registers n i (j + 1) p
  | .d :: p =>
    let r := registers n (i + 1) (j + 1) p
    (r.1 + if n ≤ i ∧ j < 2*n then 1 else 0,
     r.2 + if i < n ∧ 2*n ≤ j then 1 else 0)

def aa (n : ℕ) (p : List Step) : ℕ := (registers n 0 0 p).1
def ww (n : ℕ) (p : List Step) : ℕ := (registers n 0 0 p).2

noncomputable def pamCost (n : ℕ) (p : List Step) : ℝ :=
  18 * (n : ℝ) - 8 * (aa n p : ℝ) - 23 * (ww n p : ℝ)

noncomputable def basin (n : ℕ) : Finset (List Step) :=
  (routes n).filter fun p => ww n p = 0

noncomputable def gate (n : ℕ) : Finset (List Step) :=
  (basin n).filter fun p => aa n p = 0

inductive GapRun where
  | none | hSingle | hLong | vSingle | vLong
  deriving DecidableEq

def closeRun (δ : ℤ) : GapRun → ℤ
  | .hSingle | .vSingle => δ
  | _ => 0

def nextRun : GapRun → Step → GapRun
  | _, .d => .none
  | .hSingle, .h | .hLong, .h => .hLong
  | .vSingle, .v | .vLong, .v => .vLong
  | _, .h => .hSingle
  | _, .v => .vSingle

def transitionWeight (sub : ℕ → ℕ → ℤ) (gap δ : ℤ)
    (i j : ℕ) (r : GapRun) (s : Step) : ℤ :=
  let linear := match s with
    | .d => sub i j
    | _ => gap
  let extend := match r, s with
    | .hSingle, .h | .hLong, .h | .vSingle, .v | .vLong, .v => true
    | _, _ => false
  linear + if extend then 0 else closeRun δ r

def pathCost (sub : ℕ → ℕ → ℤ) (gap δ : ℤ) (i j : ℕ) (r : GapRun) :
    List Step → ℤ
  | [] => closeRun δ r
  | s :: tail => transitionWeight sub gap δ i j r s +
      pathCost sub gap δ (i + stepX s) (j + stepY s) (nextRun r s) tail

noncomputable def suffixHistogram (sub : ℕ → ℕ → ℤ) (gap δ : ℤ)
    (i j n m : ℕ) (r : GapRun) (energy : ℤ) : ℕ :=
  ((boundedPaths (n + m)).filter fun path =>
    offsetX path = n ∧ offsetY path = m ∧ pathCost sub gap δ i j r path = energy).card

abbrev Route (n : ℕ) := ↥(routes n)

def InBasin {n : ℕ} (p : Route n) : Prop := ww n p.val = 0

def PairNeighbor (x y : List Step) : Prop :=
  ∃ pre a b post, x = pre ++ a ++ post ∧ y = pre ++ b ++ post ∧ PairEdit a b

noncomputable def weightOnBasin (n : ℕ) (β : ℝ) (x : Route n) : ℝ :=
  if ww n x.val = 0 then
    gibbsWeight (pamCost n) β x.val / ∑ y ∈ basin n, gibbsWeight (pamCost n) β y
  else 0

abbrev Replica (n m : ℕ) := Fin m → Route n
abbrev Kernel (X : Type*) := X → X → ℝ

def Markov {X : Type*} [Fintype X] (P : Kernel X) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

def Balanced {X : Type*} (π : X → ℝ) (P : Kernel X) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

noncomputable def swapSlots {n m : ℕ} (i j : Fin m) (x : Replica n m) : Replica n m :=
  fun k => if k = i then x j else if k = j then x i else x k

noncomputable def swapKernel {n m : ℕ} (β : Fin m → ℝ) (i j : Fin m)
    (x y : Replica n m) : ℝ := by
  classical
  exact (if y = swapSlots i j x then swapAccept (β i) (β j)
      (pamCost n (x i).val) (pamCost n (x j).val) else 0) +
    (if y = x then 1 - swapAccept (β i) (β j)
      (pamCost n (x i).val) (pamCost n (x j).val) else 0)

inductive Action (n m : ℕ) where
  | local (i : Fin m) (P : Kernel (Route n))
  | swap (i j : Fin m)

noncomputable def actionKernel {n m : ℕ} (β : Fin m → ℝ) :
    Action n m → Kernel (Replica n m)
  | .local i P => fun x y => by
    classical
    exact if ∀ j, j ≠ i → x j = y j then P (x i) (y i) else 0
  | .swap i j => swapKernel β i j

def ValidAction {n m : ℕ} (β : Fin m → ℝ) : Action n m → Prop
  | .local i P =>
    Markov P ∧ Balanced (gibbs (fun x : Route n => pamCost n x.val) (β i)) P ∧
       (∀ x y, x ≠ y → 0 < P x y → PairNeighbor x.val y.val)
  | .swap i j => i ≠ j

def localCount {n m : ℕ} : List (Action n m) → ℕ
  | [] => 0
  | .local _ _ :: rest => 1 + localCount rest
  | .swap _ _ :: rest => localCount rest

noncomputable def advance {X : Type*} [Fintype X] (mass : X → ℝ) (P : Kernel X)
    (y : X) : ℝ :=
  ∑ x, mass x * P x y

noncomputable def keepBasin {n m : ℕ} (P : Kernel (Replica n m))
    (x y : Replica n m) : ℝ := by
  classical
  exact if ∀ i, InBasin (y i) then P x y else 0

noncomputable def initializeBasin {n m : ℕ} (β : Fin m → ℝ) (x : Replica n m) : ℝ :=
  ∏ i, weightOnBasin n (β i) (x i)

noncomputable def exitProbability {n m : ℕ} (β : Fin m → ℝ)
    (schedule : List (Action n m)) : ℝ :=
  1 - ∑ y, (schedule.foldl (fun mass a => advance mass (keepBasin (actionKernel β a)))
      (initializeBasin β)) y

noncomputable def coldTV {n m : ℕ} (β : Fin m → ℝ) (cold : Fin m)
    (schedule : List (Action n m)) : ℝ := by
  classical
  let final := schedule.foldl (fun mass a => advance mass (actionKernel β a))
      (initializeBasin β)
  exact (1 / 2) * ∑ p : Route n,
    |(∑ y : Replica n m, if y cold = p then final y else 0) -
        gibbs (fun a : Route n => pamCost n a.val) (β cold) p|


open scoped BigOperators

/-- Section 2, every local edit has an allowed reverse. -/
theorem local_reverse {d : ℕ} {x y : Alignment d}
    (h : LocalEdit x y) : LocalEdit y x := by
  sorry

/-- Section 2, the polymer local graph connects all states with the same word lengths. -/
theorem local_connected {d : ℕ} {lengths : Fin d → ℕ} {x y : Alignment d}
    (hx : LegalLengths lengths x) (hy : LegalLengths lengths y) :
    Relation.ReflTransGen (@LocalEdit d) x y := by
  sorry

/-- Theorem 1, detailed balance of the exchange edge. -/
theorem exchange_balance {X : Type*} [Fintype X] (cost : X → ℝ)
    (β γ : ℝ) (x y : X) :
    gibbs cost β x * gibbs cost γ y * swapAccept β γ (cost x) (cost y) =
    gibbs cost β y * gibbs cost γ x * swapAccept β γ (cost y) (cost x) := by
  sorry

/-- Section 3, the exact energy-count recursion, expressed by first-step decomposition. -/
theorem histogram_step (sub : ℕ → ℕ → ℤ) (gap δ : ℤ)
    (i j n m : ℕ) (r : GapRun) (e : ℤ) (hnm : n + m > 0) :
    suffixHistogram sub gap δ i j n m r e =
      ∑ s ∈ (Finset.univ : Finset Step).filter (fun s => stepX s ≤ n ∧ stepY s ≤ m),
        suffixHistogram sub gap δ (i + stepX s) (j + stepY s) (n - stepX s)
          (m - stepY s) (nextRun r s) (e - transitionWeight sub gap δ i j r s) := by
  sorry

/-- Theorem 2, the rank formula counts discrete energy ties once. -/
theorem swap_overlap {X : Type*} [Fintype X] (cost : X → ℝ) (β γ : ℝ)
    (ord : β ≤ γ) :
    swapMean cost β γ =
      ∑ x, ∑ y, gibbs cost β x * gibbs cost γ y *
        (if cost x < cost y then 2 else if cost x = cost y then 1 else 0) := by
  sorry

/-- Theorem 2, probabilistic overlap independent of degeneracy of energies. -/
theorem swap_total_variation {X : Type*} [Fintype X] [Nonempty X]
    (cost : X → ℝ) (β γ : ℝ) :
    swapMean cost β γ = 1 - twoLawTV (gibbs cost β) (gibbs cost γ) := by
  sorry

/-- Theorem 2, the greedy algorithm reaches the last candidate and uses the fewest rungs. -/
theorem greedy_grid_optimal (eligible : ℕ → ℕ → Prop) (last : ℕ)
    (monotoneHot : ∀ i j k, i ≤ j → j < k → eligible i k → eligible j k)
    (path : List ℕ) (hfirst : path.head? = some 0) (hlast : path.getLast? = some last)
    (hpath : feasibleGrid eligible last path) :
    ∃ grid : List ℕ, grid.head? = some 0 ∧ grid.getLast? = some last ∧
      greedyGrid eligible last grid ∧ grid.length ≤ path.length := by
  sorry

/-- Theorem 2, the continuous interval ladder bound using the total energy drop. -/
theorem continuous_ladder {X : Type*} [Fintype X] [Nonempty X]
    (cost : X → ℝ) (target βmin βmax : ℝ) (hpos : 0 < target)
    (hlt : target < 1) (hβ : βmin ≤ βmax) :
    ∃ ladder : List ℝ, ladder.head? = some βmin ∧ ladder.getLast? = some βmax ∧
      MeetsTarget cost target ladder ∧
      (ladder.length : ℝ) ≤ 2 + Real.sqrt
        ((βmax - βmin) * (meanEnergy cost βmin - meanEnergy cost βmax)) /
          (Real.sqrt 2 * (1 - target)) := by
  sorry

/-- Section 4, every one-step exit from the basin starts in the gate. -/
theorem gate_necessary (n : ℕ) {x y : Route n} (hlocal : PairNeighbor x.val y.val)
    (hx : ww n x.val = 0) (hy : 0 < ww n y.val) :
    aa n x.val = 0 := by
  sorry

/-- Lemma 3, gate rarity for the uniform path law. -/
theorem gate_rare : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 0 < n →
      ((gate n).card : ℝ) / (basin n).card ≤ C * (n : ℝ)^2 * Real.exp (-c*n) := by
  sorry

/-- Theorem 4, finite-horizon first exit and cold distance, including a beta=0 rung. -/
theorem cold_obstruction : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n m : ℕ) (β : Fin m → ℝ) (schedule : List (Action n m)), 0 < n →
      (∀ i, 0 ≤ β i) → (∀ a ∈ schedule, ValidAction β a) →
      let gap := (localCount schedule : ℝ) * C * (n : ℝ)^2 * Real.exp (-c*n)
      exitProbability β schedule ≤ gap ∧
      ∀ i : Fin m, 1 ≤ β i →
        1 - Real.exp (-(7 - 6 * Real.log (1 + Real.sqrt 2)) * n) - gap ≤
          coldTV β i schedule := by
  sorry

/-- Theorem 4, every swap with the indicated spacing has constant acceptance. -/
theorem pointwise_swap (n : ℕ) {x y : Route n} {β γ : ℝ}
    (hn : 0 < n) (hβγ : β ≤ γ) (hstep : γ - β ≤ 1 / (23 * (n : ℝ))) :
    Real.exp (-1) ≤ swapAccept β γ (pamCost n x.val) (pamCost n y.val) := by
  sorry

end PolymerTemperingChallenge
