module

public import Mathlib

@[expose] public section

/-! Independent statements for conditional motif tests. -/

noncomputable section

open scoped Classical

namespace HDPermutation

open scoped BigOperators

inductive Letter where
  | h | d | a | gap
  deriving DecidableEq

instance : Fintype Letter where
  elems := {.h, .d, .a, .gap}
  complete := by intro a; cases a <;> decide

inductive Memory where
  | clear | pending | seen
  deriving DecidableEq

instance : Fintype Memory where
  elems := {.clear, .pending, .seen}
  complete := by intro a; cases a <;> decide

/-- `pending` records a final nongap H. `seen` is absorbing. -/
def step : Memory → Letter → Memory
  | .seen, _ => .seen
  | .pending, .d => .seen
  | _, .h => .pending
  | q, .gap => q
  | _, _ => .clear

def run : Memory → List Letter → Memory
  | q, [] => q
  | q, x :: xs => run (step q x) xs

def degap (xs : List Letter) : List Letter := xs.filter (fun x => decide (x ≠ .gap))

/-- Independent word specification: an adjacent H,D pair occurs. -/
def HasHD : List Letter → Prop
  | [] => False
  | x :: xs => (x = .h ∧ xs.head? = some .d) ∨ HasHD xs

def columnStep {R : Type*} (q : R → Memory) (c : R → Letter) : R → Memory :=
  fun r => step (q r) (c r)

def decrement {C : Type*} [DecidableEq C] (m : C → ℕ) (c : C) : C → ℕ :=
  fun d => if d = c then m d - 1 else m d

def multiplicity {L C : Type*} [DecidableEq L] [DecidableEq C]
    (typeOf : L → C) (A : Finset L) (c : C) : ℕ :=
  (A.filter (fun a => typeOf a = c)).card

/-- Exhaustive recursion on distinct column labels. `gate` fixes permitted strata.
At full fuel `A.card`, each branch consumes every input label once. -/
def labelledCount {L C Q : Type*} [DecidableEq L]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) : ℕ → Finset L → Q → ℕ
  | 0, _, q => accept q
  | k + 1, A, q => ∑ a ∈ A,
      if gate (k + 1) (typeOf a) then
        labelledCount typeOf next gate accept k (A.erase a) (next q (typeOf a))
      else 0

/-- Grouped recursion; the multiplicity factor counts labelled choices exactly. -/
def groupedCount {C Q : Type*} [Fintype C] [DecidableEq C]
    (next : Q → C → Q) (gate : ℕ → C → Bool) (accept : Q → ℕ) :
    ℕ → (C → ℕ) → Q → ℕ
  | 0, _, q => accept q
  | k + 1, m, q => ∑ c,
      if gate (k + 1) c then
        m c * groupedCount next gate accept k (decrement m c) (next q c)
      else 0

def upperRank {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (x : Ω) : ℕ :=
  (Finset.univ.filter fun y => score x ≤ score y).card

def rejectionSet {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (k : ℕ) : Finset Ω :=
  Finset.univ.filter fun x => upperRank score x ≤ k

def rejectionMass {Ω I B : Type*} [Fintype Ω] [Fintype I] [LinearOrder B]
    (weight : Ω → ℝ) (score : Ω → I → B) (k : ℕ) (i : I) : ℝ :=
  ∑ ω, if upperRank (score ω) i ≤ k then weight ω else 0

def wordLikelihood {I C S : Type*} [Fintype I]
    (stratum : I → S) (law : S → C → ℝ) (word : I → C) : ℝ :=
  ∏ i, law (stratum i) (word i)

def edgeList {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | x :: y :: xs => (x, y) :: edgeList (y :: xs)

def arcRow {V : Type*} [DecidableEq V] (e : V × V) (v : V) : Letter :=
  if v = e.1 then .h else if v = e.2 then .d else .a

def hitArcs {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (order : List V) : Finset (V × V) :=
  E.filter fun e => run .clear (order.map (arcRow e)) = .seen

def motifScore {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (order : List V) : ℕ := (hitArcs E order).card

def HamiltonianOrder {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (order : List V) : Prop :=
  ∀ e ∈ edgeList order, e ∈ E

/-- All permutations of distinct vertex labels; no observed-score restriction. -/
def tailCount (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin (n + 1)) =>
    k ≤ motifScore E (List.ofFn p)).card

def hamiltonianCount (n : ℕ) (E : Finset (Fin (n + 1) × Fin (n + 1))) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin (n + 1)) =>
    HamiltonianOrder E (List.ofFn p)).card

/-- Actual ordered lists of distinct labels, formed by disjoint first-label choices. -/
def labelOrders {L : Type*} [DecidableEq L] : ℕ → Finset L → Finset (List L)
  | 0, _ => {[]}
  | n + 1, A => A.biUnion fun a => (labelOrders n (A.erase a)).image (List.cons a)

/-- Value of the terminal statistic on one literal ordered list; forbidden
stratum choices contribute zero. Fuel counts down from the requested length. -/
def orderValue {L C Q : Type*} (typeOf : L → C) (next : Q → C → Q)
    (gate : ℕ → C → Bool) (accept : Q → ℕ) : ℕ → Q → List L → ℕ
  | _, q, [] => accept q
  | n, q, a :: xs => if gate n (typeOf a) then
      orderValue typeOf next gate accept (n - 1) (next q (typeOf a)) xs else 0

def allowedOrder {L C : Type*} (typeOf : L → C)
    (gate : ℕ → C → Bool) : ℕ → List L → Bool
  | _, [] => true
  | n, a :: xs => gate n (typeOf a) && allowedOrder typeOf gate (n - 1) xs

def finishOrder {L C Q : Type*} (typeOf : L → C) (next : Q → C → Q)
    (q : Q) (xs : List L) : Q :=
  xs.foldl (fun q a => next q (typeOf a)) q

/-- The first consumed position has class `schedule (n-1)`, then `schedule (n-2)`.
Thus any fixed left-to-right stratum pattern is represented by reversing it. -/
def scheduleGate {S : Type*} [DecidableEq S] (schedule : ℕ → S)
    (fuel : ℕ) (s : S) : Bool := decide (s = schedule (fuel - 1))

def scheduleMultiplicity {S : Type*} [DecidableEq S] (schedule : ℕ → S)
    (n : ℕ) (s : S) : ℕ :=
  ((Finset.range n).filter (fun i => schedule i = s)).card

def orbitScores {G Ω B : Type*} [Group G] [MulAction G Ω]
    (statistic : Ω → B) (x : Ω) (g : G) : B := statistic (g • x)

/-- Independently drawn group elements, including a temporary distinguished draw. -/
def allDrawScores {G Ω I B : Type*} [Group G] [MulAction G Ω]
    (statistic : Ω → B) (z : Ω × (I → G)) (j : I) : B :=
  statistic (z.2 j • z.1)

/-- The distinguished coordinate is the observed data; its draw is unused. -/
def identityDrawScores {G Ω I B : Type*} [Group G] [MulAction G Ω]
    [DecidableEq I] (statistic : Ω → B) (i : I) (z : Ω × (I → G)) (j : I) : B :=
  if j = i then statistic z.1 else statistic (z.2 j • z.1)

/-- Literal observed score followed by b independently sampled group scores. -/
def plusOneScores {G Ω B : Type*} [Group G] [MulAction G Ω]
    (statistic : Ω → B) (b : ℕ) (z : Ω × (Fin b → G)) : Fin (b + 1) → B :=
  Fin.cons (statistic z.1) (fun j => statistic (z.2 j • z.1))

end HDPermutation

namespace HDPermutationChallenge

open HDPermutation
open scoped BigOperators

-- Source: HDPermutation/Automaton.lean
theorem automaton_correct (xs : List Letter) :
    run .clear xs = .seen ↔ HasHD (degap xs) := by
  sorry

-- Source: HDPermutation/Automaton.lean
theorem gap_transparent (q : Memory) (xs : List Letter) :
    run q (.gap :: xs) = run q xs := by
  sorry

-- Source: HDPermutation/Automaton.lean
theorem column_memory_card (r : ℕ) :
    Fintype.card (Fin r → Memory) = 3 ^ r := by
  sorry

-- Source: HDPermutation/Automaton.lean
theorem column_type_card (r : ℕ) :
    Fintype.card (Fin r → Letter) = 4 ^ r := by
  sorry

-- Source: HDPermutation/Dynamic.lean
theorem grouped_correct {L C Q : Type*} [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (fuel : ℕ) (A : Finset L) (q : Q) :
    groupedCount next gate accept fuel (multiplicity typeOf A) q =
      labelledCount typeOf next gate accept fuel A q := by
  sorry

-- Source: HDPermutation/Orders.lean
theorem mem_labelOrders_full_iff {L : Type*} [DecidableEq L]
    (A : Finset L) (xs : List L) :
    xs ∈ labelOrders A.card A ↔ xs.Perm A.toList := by
  sorry

-- Source: HDPermutation/Orders.lean
theorem grouped_eq_sum_permutations {L C Q : Type*}
    [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (A : Finset L) (q : Q) :
    groupedCount next gate accept A.card (multiplicity typeOf A) q =
      ∑ xs ∈ A.toList.permutations.toFinset,
        if allowedOrder typeOf gate A.card xs then
          accept (finishOrder typeOf next q xs) else 0 := by
  sorry

-- Source: HDPermutation/Orders.lean
theorem finishOrder_column_apply {L R : Type*}
    (columnOf : L → R → Letter) (q : R → Memory) (xs : List L) (r : R) :
    finishOrder columnOf columnStep q xs r =
      run (q r) (xs.map (fun a => columnOf a r)) := by
  sorry

-- Source: HDPermutation/Orders.lean
theorem permuted_row_spec {L R : Type*}
    (columnOf : L → R → Letter) (xs : List L) (r : R) :
    finishOrder columnOf columnStep (fun _ => .clear) xs r = .seen ↔
      HasHD (degap (xs.map (fun a => columnOf a r))) := by
  sorry

-- Source: HDPermutation/Orders.lean
theorem grouped_stratified_total {L C S Q : Type*}
    [DecidableEq L] [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (typeOf : L → C) (classOf : C → S) (next : Q → C → Q)
    (schedule : ℕ → S) (A : Finset L) (q : Q)
    (hcounts : multiplicity (fun a => classOf (typeOf a)) A =
      scheduleMultiplicity schedule A.card) :
    groupedCount next (fun k c => scheduleGate schedule k (classOf c)) (fun _ => 1)
      A.card (multiplicity typeOf A) q =
        ∏ s, (multiplicity (fun a => classOf (typeOf a)) A s).factorial := by
  sorry

-- Source: HDPermutation/Orders.lean
theorem stratified_permutations_card {L C S : Type*}
    [DecidableEq L] [Fintype S] [DecidableEq S]
    (typeOf : L → C) (classOf : C → S) (schedule : ℕ → S) (A : Finset L)
    (hcounts : multiplicity (fun a => classOf (typeOf a)) A =
      scheduleMultiplicity schedule A.card) :
    (A.toList.permutations.toFinset.filter fun xs =>
      allowedOrder typeOf (fun k c => scheduleGate schedule k (classOf c)) A.card xs).card =
        ∏ s, (multiplicity (fun a => classOf (typeOf a)) A s).factorial := by
  sorry

-- Source: HDPermutation/Dynamic.lean
theorem state_box_card {C : Type*} [Fintype C] (m : C → ℕ) (r : ℕ) :
    Fintype.card (((c : C) → Fin (m c + 1)) × (Fin r → Memory)) =
      (∏ c, (m c + 1)) * 3 ^ r := by
  sorry

-- Source: HDPermutation/Complexity.lean
theorem tagged_column_type_card {S : Type*} [Fintype S] (r : ℕ) :
    Fintype.card (S × (Fin r → Letter)) = Fintype.card S * 4 ^ r := by
  sorry

-- Source: HDPermutation/Complexity.lean
theorem candidate_transition_card {C : Type*} [Fintype C] (m : C → ℕ) (r : ℕ) :
    Fintype.card (C × (((c : C) → Fin (m c + 1)) × (Fin r → Memory))) =
      Fintype.card C * ((∏ c, (m c + 1)) * 3 ^ r) := by
  sorry

-- Source: HDPermutation/Rank.lean
theorem rank_card_bound {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (k : ℕ) : (rejectionSet score k).card ≤ k := by
  sorry

-- Source: HDPermutation/Rank.lean
theorem upperRank_positive {Ω B : Type*} [Fintype Ω] [LinearOrder B]
    (score : Ω → B) (x : Ω) : 1 ≤ upperRank score x := by
  sorry

-- Source: HDPermutation/Rank.lean
theorem stratified_likelihood_invariant {I C S : Type*} [Fintype I]
    (stratum : I → S) (law : S → C → ℝ) (word : I → C)
    (p : Equiv.Perm I) (hp : ∀ i, stratum (p i) = stratum i) :
    wordLikelihood stratum law (fun i => word (p i)) =
      wordLikelihood stratum law word := by
  sorry

-- Source: HDPermutation/Randomization.lean
theorem exact_group_probability_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hnorm : ∑ x, weight x = 1)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (k : ℕ) :
    rejectionMass weight (orbitScores statistic) k (1 : G) ≤
      (k : ℝ) / Fintype.card G := by
  sorry

-- Source: HDPermutation/Randomization.lean
theorem plus_one_rank_formula {G Ω B : Type*} [Group G] [MulAction G Ω]
    [LinearOrder B] (statistic : Ω → B) (b : ℕ) (z : Ω × (Fin b → G)) :
    upperRank (plusOneScores statistic b z) 0 =
      1 + (Finset.univ.filter fun j : Fin b =>
        statistic z.1 ≤ statistic (z.2 j • z.1)).card := by
  sorry

-- Source: HDPermutation/Randomization.lean
theorem monte_carlo_probability_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hnorm : ∑ x, weight x = 1)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (b k : ℕ) :
    rejectionMass (fun z : Ω × (Fin b → G) => weight z.1)
        (plusOneScores statistic b) k (0 : Fin (b + 1)) /
          ((Fintype.card G ^ b : ℕ) : ℝ) ≤
      (k : ℝ) / (b + 1 : ℕ) := by
  sorry

-- Source: HDPermutation/Graph.lean
theorem arcRow_h_iff {V : Type*} [DecidableEq V] (e : V × V) (v : V) :
    arcRow e v = .h ↔ v = e.1 := by
  sorry

-- Source: HDPermutation/Graph.lean
theorem arcRow_d_iff {V : Type*} [DecidableEq V] (e : V × V)
    (hne : e.1 ≠ e.2) (v : V) : arcRow e v = .d ↔ v = e.2 := by
  sorry

-- Source: HDPermutation/Graph.lean
theorem encoded_hit_iff {V : Type*} [DecidableEq V]
    (e : V × V) (hne : e.1 ≠ e.2) (w : List V) :
    run .clear (w.map (arcRow e)) = .seen ↔ e ∈ edgeList w := by
  sorry

-- Source: HDPermutation/Graph.lean
theorem motifScore_eq {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2) (w : List V) :
    motifScore E w = (E ∩ (edgeList w).toFinset).card := by
  sorry

-- Source: HDPermutation/Graph.lean
theorem motifScore_le {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (w : List V) (hw : w.Nodup) : motifScore E w ≤ w.length - 1 := by
  sorry

-- Source: HDPermutation/Graph.lean
theorem maximal_score_iff {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (w : List V) (hw : w.Nodup) :
    w.length - 1 ≤ motifScore E w ↔ HamiltonianOrder E w := by
  sorry

-- Source: HDPermutation/Graph.lean
theorem tailCount_eq_hamiltonian (n : ℕ)
    (E : Finset (Fin (n + 1) × Fin (n + 1)))
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) : tailCount n E n = hamiltonianCount n E := by
  sorry

end HDPermutationChallenge
