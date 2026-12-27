import Mathlib

/-! Definitions shared verbatim by the library and the independent Challenge.
Trees on five taxa are encoded by their two disjoint cherries. Trees on six
taxa are encoded by their internal star/path shape and a permutation of leaves.
No numerical score or summary identity is part of these definitions. -/

namespace QDSInformation

open scoped BigOperators

abbrev Tree5 := Fin 15
abbrev Input5 := Fin 5 → Fin 3
abbrev Pair5 := Fin 10
abbrev Summary5 := Pair5 → ℕ

def pairs5 : Pair5 → Fin 5 × Fin 5 :=
  ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

/-- Two cherries; every pair of disjoint unordered taxon pairs occurs once. -/
def cherries5 : Tree5 → Pair5 × Pair5 :=
  ![(0,7), (1,5), (2,4), (0,8), (1,6), (3,4), (0,9), (2,6),
    (3,5), (1,9), (2,8), (3,7), (4,9), (5,8), (6,7)]

def quartetId5 (q : Fin 5) (r : Fin 3) : Tree5 :=
  ⟨3 * q.val + r.val, by omega⟩

def support5 (t : Tree5) : Finset (Fin 5) :=
  let c := cherries5 t
  {(pairs5 c.1).1, (pairs5 c.1).2, (pairs5 c.2).1, (pairs5 c.2).2}

/-- A five-leaf tree displays a quartet exactly when one of its two cherries
is one of the quartet's two pairs. -/
def agrees5 (t : Tree5) (q : Fin 5) (r : Fin 3) : Bool :=
  let a := cherries5 t
  let b := cherries5 (quartetId5 q r)
  a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

def score5 (s : Input5) (t : Tree5) : ℕ :=
  ∑ q : Fin 5, if agrees5 t q (s q) then 1 else 0

def pairSeparated5 (t : Tree5) (e : Pair5) : Bool :=
  let p := pairs5 e
  decide (p.1 ∈ support5 t ∧ p.2 ∈ support5 t) &&
    !(e == (cherries5 t).1 || e == (cherries5 t).2)

def separation5 (s : Input5) (e : Pair5) : ℕ :=
  ∑ q : Fin 5, if pairSeparated5 (quartetId5 q (s q)) e then 1 else 0

def summary5 (s : Input5) : Summary5 := fun e => 2 * separation5 s e + 6

def starSummary5 : Summary5 := fun _ => 10

/-- Rows use the four-subsets 0123, 0124, 0134, 0234, 1234; within each
increasing a<b<c<d, codes 0,1,2 mean ab|cd, ac|bd, ad|bc. -/
def profiles5 : Fin 6 → Input5 :=
  ![![0,1,2,1,0], ![0,2,1,0,1], ![1,0,1,2,0],
    ![1,2,0,1,2], ![2,0,2,0,2], ![2,1,0,2,1]]

def containsTreeQuartet5 (s : Input5) (t : Tree5) : Bool :=
  decide (∃ q : Fin 5, quartetId5 q (s q) = t)

def win5 (i : Fin 6) (t : Tree5) : ℕ :=
  if score5 (profiles5 i) t = 2 then 1 else 0

def expectedScore5 {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (choose : Ω → Tree5) (i : Fin 6) : ℝ :=
  ∑ ω, w ω * (score5 (profiles5 i) (choose ω) : ℝ)

def expectedWin5 {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (choose : Ω → Tree5) (i : Fin 6) : ℝ :=
  ∑ ω, w ω * (win5 i (choose ω) : ℝ)

def blockScore {k : ℕ} (s : Fin k → Fin 6) (t : Fin k → Tree5) : ℕ :=
  ∑ b, score5 (profiles5 (s b)) (t b)

def blockSummary {k : ℕ} (s : Fin k → Fin 6) :
    (Fin k × Pair5) → ℕ := fun e => summary5 (profiles5 (s e.1)) e.2

def expectedBlockScore {k : ℕ} {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (choose : Ω → Fin k → Tree5) (s : Fin k → Fin 6) : ℝ :=
  ∑ ω, w ω * (blockScore s (choose ω) : ℝ)

abbrev RawQuartet (α : Type*) := (α × α) × (α × α)

def atom {α : Type*} [DecidableEq α] (x a : α) : ℕ := if x = a then 1 else 0

/-- Symmetric incidence of the pair {a,b}. -/
def pairMass {α : Type*} [DecidableEq α] (a b x y : α) : ℕ :=
  atom x a * atom y b + atom x b * atom y a

/-- For four distinct taxa this is precisely the indicator that q separates x,y.
The polynomial definition also gives a harmless value on degenerate tuples. -/
def crossMass {α : Type*} [DecidableEq α] (q : RawQuartet α) (x y : α) : ℕ :=
  pairMass q.1.1 q.2.1 x y + pairMass q.1.1 q.2.2 x y +
  pairMass q.1.2 q.2.1 x y + pairMass q.1.2 q.2.2 x y

def rawSummary {α : Type*} [DecidableEq α] (Q : List (RawQuartet α))
    (x y : α) : ℕ := (Q.map (fun q => crossMass q x y)).sum

def rawQuartet5 (t : Tree5) : RawQuartet (Fin 5) :=
  (pairs5 (cherries5 t).1, pairs5 (cherries5 t).2)

def localSeparation5 (s : Input5) (a b : Fin 5) : ℕ :=
  ∑ q : Fin 5, crossMass (rawQuartet5 (quartetId5 q (s q))) a b

/-- The actual QDS distance matrix for the sparse input on k disjoint
five-taxon blocks, with the ambient additive term 2(5k)-4. -/
def blockDistance {k : ℕ} (s : Fin k → Fin 6)
    (x y : Fin k × Fin 5) : ℕ :=
  if x = y then 0 else
    2 * (if x.1 = y.1 then localSeparation5 (profiles5 (s x.1)) x.2 y.2 else 0)
      + 2 * (5 * k) - 4

def pairs4 : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def split4 (r : Fin 3) : RawQuartet (Fin 4) :=
  if r = 0 then ((0,1),(2,3)) else if r = 1 then ((0,2),(1,3))
  else ((0,3),(1,2))

def summary4 (r : Fin 3) (e : Fin 6) : ℕ :=
  2 * crossMass (split4 r) (pairs4 e).1 (pairs4 e).2 + 4

def tradeLeft {α : Type*} (a b c d e : α) : List (RawQuartet α) :=
  [((a,c),(b,e)), ((a,e),(c,d)), ((b,c),(d,e))]

def tradeRight {α : Type*} (a b c d e : α) : List (RawQuartet α) :=
  [((a,e),(b,c)), ((a,c),(d,e)), ((b,e),(c,d))]

abbrev Pair6 := Fin 15
abbrev Input6 := Fin 15 → Fin 3
abbrev Tree6 := Bool × Equiv.Perm (Fin 6)

def pairs6 : Pair6 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),
    (1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def supports6 : Fin 15 → Fin 4 → Fin 6 :=
  ![![0,1,2,3], ![0,1,2,4], ![0,1,2,5], ![0,1,3,4], ![0,1,3,5],
    ![0,1,4,5], ![0,2,3,4], ![0,2,3,5], ![0,2,4,5], ![0,3,4,5],
    ![1,2,3,4], ![1,2,3,5], ![1,2,4,5], ![1,3,4,5], ![2,3,4,5]]

def split6 (q : Fin 15) (r : Fin 3) : RawQuartet (Fin 6) :=
  let a := supports6 q 0; let b := supports6 q 1
  let c := supports6 q 2; let d := supports6 q 3
  if r = 0 then ((a,b),(c,d)) else if r = 1 then ((a,c),(b,d)) else ((a,d),(b,c))

/-- false = three-cherry internal star, true = internal path (caterpillar).
The permutation sends each label to its position in the displayed shape. -/
def displays6 (t : Tree6) (q : RawQuartet (Fin 6)) : Bool :=
  let a := (t.2 q.1.1).val; let b := (t.2 q.1.2).val
  let c := (t.2 q.2.1).val; let d := (t.2 q.2.2).val
  if t.1 then
    decide ((a < c ∧ a < d ∧ b < c ∧ b < d) ∨
      (c < a ∧ c < b ∧ d < a ∧ d < b))
  else decide (a / 2 = b / 2 ∨ c / 2 = d / 2)

def signature6 (t : Tree6) : Input6 := fun q =>
  if displays6 t (split6 q 0) then 0
  else if displays6 t (split6 q 1) then 1 else 2

def score6 (s : Input6) (t : Tree6) : ℕ :=
  ∑ q, if signature6 t q = s q then 1 else 0

def summary6 (s : Input6) (e : Pair6) : ℕ :=
  2 * (∑ q : Fin 15, crossMass (split6 q (s q)) (pairs6 e).1 (pairs6 e).2) + 8

def witnessA6 : Input6 := ![0,1,2,2,0,0,2,0,1,2,0,2,2,1,1]
def witnessB6 : Input6 := ![0,2,2,2,0,0,0,0,1,2,2,2,2,1,1]
def optimumA6 : Input6 := ![2,2,2,2,0,1,2,0,1,1,0,0,0,1,1]
def optimumB6 : Input6 := ![0,2,0,2,0,1,2,0,1,1,2,0,1,1,1]

end QDSInformation

namespace QDSInformationChallenge
open QDSInformation
open scoped BigOperators

theorem profiles_distinct : Function.Injective profiles5 := by
  sorry

theorem four_summary_injective : Function.Injective summary4 := by
  sorry

theorem five_summary (i : Fin 6) : summary5 (profiles5 i) = starSummary5 := by
  sorry

theorem local_separation : ∀ (i : Fin 6) (a b : Fin 5),
    localSeparation5 (profiles5 i) a b = if a = b then 0 else 2 := by
  sorry

theorem five_fiber : ∀ s : Input5,
    summary5 s = starSummary5 ↔ ∃ i : Fin 6, s = profiles5 i := by
  sorry

theorem five_score_formula : ∀ (i : Fin 6) (t : Tree5),
    score5 (profiles5 i) t + (if containsTreeQuartet5 (profiles5 i) t then 1 else 0) = 2 := by
  sorry

theorem five_score_bounds : ∀ (i : Fin 6) (t : Tree5),
    1 ≤ score5 (profiles5 i) t ∧ score5 (profiles5 i) t ≤ 2 := by
  sorry

theorem five_optimum : ∀ i : Fin 6, ∃ t : Tree5, score5 (profiles5 i) t = 2 := by
  sorry

theorem five_bad_input : ∀ t : Tree5, ∃ i : Fin 6, score5 (profiles5 i) t = 1 := by
  sorry

theorem five_score_column : ∀ t : Tree5, ∑ i : Fin 6, score5 (profiles5 i) t = 10 := by
  sorry

theorem five_score_row : ∀ i : Fin 6, ∑ t : Tree5, score5 (profiles5 i) t = 25 := by
  sorry

theorem five_win_column : ∀ t : Tree5, ∑ i : Fin 6, win5 i t = 4 := by
  sorry

theorem five_win_row : ∀ i : Fin 6, ∑ t : Tree5, win5 i t = 10 := by
  sorry

theorem deterministic_obstruction (decode : Summary5 → Tree5) :
    ∃ i : Fin 6, score5 (profiles5 i) (decode (summary5 (profiles5 i))) = 1 := by
  sorry

theorem expected_score_total {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∑ i : Fin 6, expectedScore5 w choose i = 10 := by
  sorry

theorem expected_win_total {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∑ i : Fin 6, expectedWin5 w choose i = 4 := by
  sorry

theorem randomized_score_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ i : Fin 6, expectedScore5 w choose i ≤ (5 : ℝ) / 3 := by
  sorry

theorem randomized_win_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ i : Fin 6, expectedWin5 w choose i ≤ (2 : ℝ) / 3 := by
  sorry

theorem uniform_score_attains (i : Fin 6) :
    expectedScore5 (fun _ : Tree5 => (1 : ℝ) / 15) id i = (5 : ℝ) / 3 := by
  sorry

theorem uniform_probability :
    (∀ _t : Tree5, 0 ≤ (1 : ℝ) / 15) ∧
      (∑ _t : Tree5, (1 : ℝ) / 15) = 1 := by
  sorry

theorem uniform_win_attains (i : Fin 6) :
    expectedWin5 (fun _ : Tree5 => (1 : ℝ) / 15) id i = (2 : ℝ) / 3 := by
  sorry

theorem block_summary_constant {k : ℕ} (s r : Fin k → Fin 6) :
    blockSummary s = blockSummary r := by
  sorry

theorem block_distance_constant {k : ℕ} (s r : Fin k → Fin 6) :
    blockDistance s = blockDistance r := by
  sorry

theorem block_score_bound {k : ℕ} (s : Fin k → Fin 6) (t : Fin k → Tree5) :
    blockScore s t ≤ 2 * k := by
  sorry

theorem block_optimum {k : ℕ} (s : Fin k → Fin 6) :
    ∃ t : Fin k → Tree5, blockScore s t = 2 * k := by
  sorry

theorem block_bad_input {k : ℕ} (t : Fin k → Tree5) :
    ∃ s : Fin k → Fin 6, blockScore s t = k := by
  sorry

theorem expected_block_decomposition {k : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Fin k → Tree5) (s : Fin k → Fin 6) :
    expectedBlockScore w choose s =
      ∑ b : Fin k, expectedScore5 w (fun ω => choose ω b) (s b) := by
  sorry

theorem randomized_block_bound {k : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (choose : Ω → Fin k → Tree5) (hmass : ∑ ω, w ω = 1) :
    ∃ s : Fin k → Fin 6, expectedBlockScore w choose s ≤ (5 : ℝ) / 3 * k := by
  sorry

theorem three_quartet_trade {α : Type*} [DecidableEq α]
    (a b c d e x y : α) :
    rawSummary (tradeLeft a b c d e) x y =
      rawSummary (tradeRight a b c d e) x y := by
  sorry

theorem trade_in_common_context {α : Type*} [DecidableEq α]
    (a b c d e x y : α) (Q : List (RawQuartet α)) :
    rawSummary (Q ++ tradeLeft a b c d e) x y =
      rawSummary (Q ++ tradeRight a b c d e) x y := by
  sorry

theorem six_summary : summary6 witnessA6 = summary6 witnessB6 := by
  sorry

theorem six_optima_distinct : optimumA6 ≠ optimumB6 := by
  sorry

theorem six_optima_realizable :
    (∃ t : Tree6, signature6 t = optimumA6) ∧
    (∃ t : Tree6, signature6 t = optimumB6) := by
  sorry

theorem six_unique_A : ∀ t : Tree6,
    score6 witnessA6 t ≤ 9 ∧ (score6 witnessA6 t = 9 ↔ signature6 t = optimumA6) := by
  sorry

theorem six_unique_B : ∀ t : Tree6,
    score6 witnessB6 t ≤ 9 ∧ (score6 witnessB6 t = 9 ↔ signature6 t = optimumB6) := by
  sorry

theorem six_no_common_optimum : ∀ t : Tree6,
    score6 witnessA6 t ≤ 8 ∨ score6 witnessB6 t ≤ 8 := by
  sorry

theorem six_decoder_obstruction (decode : (Pair6 → ℕ) → Tree6) :
    score6 witnessA6 (decode (summary6 witnessA6)) ≤ 8 ∨
      score6 witnessB6 (decode (summary6 witnessB6)) ≤ 8 := by
  sorry

theorem six_optimal_lottery :
    ∃ a b : Tree6, score6 witnessA6 a = 9 ∧ score6 witnessB6 a = 8 ∧
      score6 witnessA6 b = 8 ∧ score6 witnessB6 b = 9 := by
  sorry

theorem six_randomized_obstruction {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (decode : (Pair6 → ℕ) → Ω → Tree6)
    (hnonneg : ∀ ω, 0 ≤ w ω) (hmass : ∑ ω, w ω = 1) :
    (∑ ω, w ω * (score6 witnessA6 (decode (summary6 witnessA6) ω) : ℝ)) ≤ 17 / 2 ∨
    (∑ ω, w ω * (score6 witnessB6 (decode (summary6 witnessB6) ω) : ℝ)) ≤ 17 / 2 := by
  sorry

end QDSInformationChallenge
