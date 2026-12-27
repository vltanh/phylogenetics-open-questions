module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace PairedMarkers

inductive Site where
  | a | b
  deriving DecidableEq, Fintype

inductive Kind where
  | a (value : Bool)
  | b (value : Bool)
  | both (first second : Bool)
  deriving DecidableEq, Fintype

def allele : Kind → Site → Option Bool
  | .a x, .a => some x
  | .b x, .b => some x
  | .both x _, .a => some x
  | .both _ y, .b => some y
  | _, _ => none

def flip : Kind → Site → Option Kind
  | .a x, .a => some (.a (!x))
  | .b x, .b => some (.b (!x))
  | .both x y, .a => some (.both (!x) y)
  | .both x y, .b => some (.both x (!y))
  | _, _ => none

def split : Kind → Option (Kind × Kind)
  | .both x y => some (.a x, .b y)
  | _ => none

def conflict (x y : Option Bool) : Bool :=
  match x, y with
  | some a, some b => a != b
  | _, _ => false

def union (a b : Kind) : Option Kind :=
  if conflict (allele a .a) (allele b .a) || conflict (allele a .b) (allele b .b)
  then none
  else match (allele a .a).or (allele b .a), (allele a .b).or (allele b .b) with
    | some x, some y => some (.both x y)
    | some x, none => some (.a x)
    | none, some y => some (.b y)
    | none, none => none

structure Rates where
  coal : ℝ
  recomb : ℝ
  mutation : Site → ℝ

def Rates.Valid (R : Rates) : Prop :=
  0 < R.coal ∧ 0 ≤ R.recomb ∧ ∀ s, 0 ≤ R.mutation s

abbrev RawCounts := Kind → ℕ
abbrev Counts (n : ℕ) := Kind → Fin (n + 1)

def raw {n : ℕ} (x : Counts n) : RawCounts := fun a => (x a).val

def listCount (l : List Kind) : RawCounts :=
  fun a => (l.filter fun k => decide (k = a)).length

def siteTotal (x : RawCounts) (s : Site) : ℕ :=
  ∑ a : Kind, if (allele a s).isSome then x a else 0

def Shift (x y : RawCounts) (removed inserted : List Kind) : Prop :=
  ∀ a, y a + listCount removed a = x a + listCount inserted a

noncomputable def singleRate (R : Rates) (x : RawCounts) (y : Option RawCounts) (a : Kind) : ℝ := by
  classical
  exact match y with
  | none => 0
  | some z =>
      (∑ s : Site, match flip a s with
        | none => 0
        | some b => if Shift x z [a] [b] then R.mutation s else 0) +
      (match split a with
        | none => 0
        | some (b,c) => if Shift x z [a] [b,c] then R.recomb else 0)

noncomputable def pairRate (R : Rates) (x : RawCounts) (y : Option RawCounts)
    (a b : Kind) : ℝ := by
  classical
  exact match union a b, y with
  | none, none => R.coal
  | some c, some z => if Shift x z [a,b] [c] then R.coal else 0
  | _, _ => 0

noncomputable def countRate (R : Rates) (x : RawCounts) (y : Option RawCounts) : ℝ := by
  classical
  exact
    (∑ a : Kind, (x a : ℝ) * singleRate R x y a) +
    (∑ a : Kind, ∑ b : Kind,
      (if a = b then (Nat.choose (x a) 2 : ℝ) else (x a : ℝ) * (x b : ℝ) / 2) *
      pairRate R x y a b)

noncomputable def labelledRate (R : Rates) (l : List Kind) (y : Option RawCounts) : ℝ := by
  classical
  exact
    (∑ i : Fin l.length, singleRate R (listCount l) y (l.get i)) +
    (∑ i : Fin l.length, ∑ j : Fin l.length,
      if i.val < j.val then pairRate R (listCount l) y (l.get i) (l.get j) else 0)

/-- Theorem 2. Lumping a process with individual chromosome identities yields the
same rates, including the failure intensity. -/
theorem count_generator_agrees (R : Rates) (hR : R.Valid)
    (l : List Kind) (target : Option RawCounts) :
    labelledRate R l target = countRate R (listCount l) target := by
  sorry

def Permitted {n : ℕ} (x : Counts n) (s : Site) (seen : Site → Bool) : Prop :=
  if seen s then 1 ≤ siteTotal (raw x) s ∧ siteTotal (raw x) s ≤ n
  else siteTotal (raw x) s = 0

def Terminal {n : ℕ} (x : Counts n) (seen : Site → Bool) : Prop :=
  ∀ s : Site, siteTotal (raw x) s = if seen s then 1 else 0

noncomputable def generator {n : ℕ} (R : Rates) (x y : Counts n) : ℝ := by
  classical
  exact if x = y then
    - (∑ z : Counts n, countRate R (raw x) (some (raw z))) -
      countRate R (raw x) none
  else countRate R (raw x) (some (raw y))

noncomputable def rootFactor (seen : Site → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ (Finset.univ.filter (fun s : Site => seen s = true)).card

noncomputable def RootSolution {n : ℕ} (R : Rates) (seen : Site → Bool)
    (h : {x : Counts n // ∀ s, Permitted x s seen} → ℝ) : Prop := by
  classical
  letI := Fintype.ofFinite {x : Counts n // ∀ s, Permitted x s seen}
  exact ∀ x, if Terminal x.val seen then h x = rootFactor seen
      else ∑ y : {x : Counts n // ∀ s, Permitted x s seen},
        generator R x.val y.val * h y = 0

/-- Theorem 2. The root has a unique harmonic solution with the stated success boundary
and zero value on failure, which is encoded by the missing failure column. -/
theorem unique_root_solution (n : ℕ) (R : Rates) (hR : R.Valid)
    (seen : Site → Bool) :
    ∃! h, RootSolution (n := n) R seen h := by
  sorry

/-- Theorem 2. At most the stated number of nonfailure states is needed. -/
theorem state_count_bound (n : ℕ) (seen : Site → Bool) :
    Nat.card {x : Counts n // ∀ s, Permitted x s seen} ≤ (n + 1) ^ 8 := by
  sorry

/-- Lemma 1. On a fixed unmarked ARG, consider the two marginal edge families.
At each site assignments already encode consistency at mergers by using one variable
per marginal vertex. The forward-to-backward identity holds for every finite such graph. -/
theorem reversed_assignment_weights {V : Site → Type*}
    [∀ s, Fintype (V s)]
    (edges : (s : Site) → List (V s × V s))
    (obs : (s : Site) → V s → Option Bool)
    (seen : Site → Bool)
    (P : (s : Site) → V s × V s → Bool → Bool → ℝ)
    (hSym : ∀ s e a b, P s e a b = P s e b a) :
    letI := Classical.propDecidable
    (rootFactor seen * ∑ x : ((s : Site) → V s → Bool),
      (if ∀ s v b, obs s v = some b → x s v = b then
        ∏ s : Site, ((edges s).map fun e => P s e (x s e.1) (x s e.2)).prod
        else 0)) =
    rootFactor seen * ∑ x : ((s : Site) → V s → Bool),
      (if ∀ s v b, obs s v = some b → x s v = b then
        ∏ s : Site, ((edges s).map fun e => P s e (x s e.2) (x s e.1)).prod
        else 0) := by
  sorry

structure Branch where
  duration : ℝ
  rates : Rates

noncomputable def edgeKernel (n : ℕ) (b : Branch) : Matrix (Counts n) (Counts n) ℝ :=
  NormedSpace.exp (b.duration • ((fun x y => generator b.rates x y) : Matrix (Counts n) (Counts n) ℝ))

/-- A binary population tree. Each child's population branch ends at the join. -/
inductive Tree (n : ℕ) where
  | leaf (observed : Counts n)
  | join (left : Tree n) (leftBranch : Branch) (right : Tree n) (rightBranch : Branch)

def IsJoin {n : ℕ} (x y z : Counts n) : Prop :=
  ∀ a, raw x a + raw y a = raw z a

noncomputable def message {n : ℕ} : Tree n → Counts n → ℝ
  | .leaf y, z => by
      classical
      exact if y = z then 1 else 0
  | .join left bL right bR, z => by
      classical
      exact ∑ a : Counts n, ∑ b : Counts n,
        if IsJoin a b z then
          (∑ i : Counts n, message left i * edgeKernel n bL i a) *
          (∑ j : Counts n, message right j * edgeKernel n bR j b)
        else 0

noncomputable def likelihood {n : ℕ} (tree : Tree n) (seen : Site → Bool)
    (h : {x : Counts n // ∀ s, Permitted x s seen} → ℝ) : ℝ := by
  letI := Fintype.ofFinite {x : Counts n // ∀ s, Permitted x s seen}
  exact ∑ x, message tree x.val * h x

/-- Theorem 2. The branch-action and convolution step equals the joint
summation over the two child states and both propagated endpoints. -/
theorem joined_message {n : ℕ} (L R : Tree n) (bL bR : Branch) (z : Counts n) :
    letI := Classical.propDecidable
    message (.join L bL R bR) z =
      ∑ i : Counts n, ∑ j : Counts n, ∑ a : Counts n, ∑ b : Counts n,
        if IsJoin a b z then
          message L i * message R j * edgeKernel n bL i a * edgeKernel n bR j b
        else 0 := by
  sorry

/-- Corollary 3. The two-chromosome agreement covariance is strictly positive
when the two loci share one genealogy and the mutation rates are positive. -/
theorem two_chromosome_covariance_positive (c uA uB : ℝ)
    (hc : 0 < c) (huA : 0 < uA) (huB : 0 < uB) :
    0 < (c / (c + 4*uA + 4*uB) - c^2 / ((c + 4*uA)*(c + 4*uB))) / 4 := by
  sorry

end PairedMarkers
