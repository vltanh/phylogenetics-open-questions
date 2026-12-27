module
public import Mathlib

@[expose] public noncomputable section
namespace QuartetThreshold

abbrev Graph := Finset (ℕ × ℕ)
abbrev Four (n : ℕ) := {v : Fin 4 → Fin n // StrictMono v}
abbrev Table (n : ℕ) := Four n → Fin 3

def vertices (n : ℕ) : Finset ℕ := Finset.range (2*n-2)
def pool (n : ℕ) : Graph := (vertices n).product (vertices n)
def adj (t : Graph) (a b : ℕ) : Prop := (a,b) ∈ t ∨ (b,a) ∈ t

def Tree (n : ℕ) (t : Graph) : Prop :=
  t ⊆ pool n ∧ (∀ e ∈ t, e.1 < e.2) ∧
  (∀ x ∈ vertices n, ∀ y ∈ vertices n, Relation.ReflTransGen (adj t) x y) ∧
  t.card + 1 = (vertices n).card ∧
  ∀ i ∈ vertices n, (t.filter (fun e => e.1 = i ∨ e.2 = i)).card = if i < n then 1 else 3

def pairSplit (t : Graph) (a b c d : ℕ) : Prop :=
  ∃ e ∈ t, let reach := Relation.ReflTransGen (adj (t.erase e))
           reach a b ∧ reach c d ∧ ¬ reach a c

/-- Values 0, 1, 2 specify ab|cd, ac|bd, ad|bc in increasing taxon order. -/
def displays {n : ℕ} (t : Graph) (s : Four n) (v : Fin 3) : Prop :=
  let a := (s.val 0).val
  let b := (s.val 1).val
  let c := (s.val 2).val
  let d := (s.val 3).val
  if v = 0 then pairSplit t a b c d
  else if v = 1 then pairSplit t a c b d else pairSplit t a d b c

def errors {n : ℕ} (q : Table n) (t : Graph) : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Four n => ¬ displays t s (q s)).card

def budget (n k : ℕ) : ℕ := (n-3)/2+k
def cap (n : ℕ) : ℕ := (3*n)/2

def fits {n : ℕ} (q : Table n) (b : ℕ) (t : Graph) : Prop := Tree n t ∧ errors q t ≤ b

def correct {n : ℕ} (q : Table n) (b : ℕ) : Option Graph → Prop
  | none => ¬ ∃ t, fits q b t
  | some t => fits q b t

/-- Named external input: Theorem 2.4 and Fig. 2 of Wu, You and Lin at c=3/2.
A successful result is optimal, and overflow excludes every tree at cap. -/
def WuYouLin24 (solver : (n : ℕ) → Table n → Option Graph) : Prop :=
  ∀ n, 4 ≤ n → ∀ q, match solver n q with
    | none => ¬ ∃ t, fits q (cap n) t
    | some t => fits q (cap n) t ∧ ∀ u, Tree n u → errors q t ≤ errors q u

def exhaustive {n : ℕ} (q : Table n) (b : ℕ) : Option Graph := by
  classical
  exact ((pool n).powerset.toList).find? fun t => decide (fits q b t)

def solve (solver : (n : ℕ) → Table n → Option Graph) (n k : ℕ) (q : Table n) :
    Option Graph := by
  classical
  exact if k ≤ n then (solver n q).bind fun t =>
      if errors q t ≤ budget n k then some t else none
    else exhaustive q (budget n k)

/-- Runtime envelopes use the operation counts derived in the manuscript.
The common multiplicative big-O constant is omitted. -/
def branchEnvelope (n k : ℕ) : ℕ :=
  if k ≤ n then (n+1)^20 else 2^(4*n^2)*(n+1)^5

end QuartetThreshold

namespace QuartetThresholdChallenge
open QuartetThreshold

theorem cap_covers (n k : ℕ) (hn : 4 ≤ n) (hk : k ≤ n) :
    budget n k ≤ cap n := by
  unfold budget cap
  omega

theorem exhaustive_correct (n b : ℕ) (hn : 4 ≤ n) (q : Table n) :
    correct q b (exhaustive q b) := by
  sorry

theorem search_correct (solver : (n : ℕ) → Table n → Option Graph)
    (hWYL : WuYouLin24 solver) (n k : ℕ) (hn : 4 ≤ n) (q : Table n) :
    correct q (budget n k) (solve solver n k q) := by
  sorry

theorem fpt_envelope (n k : ℕ) :
    branchEnvelope n k ≤ (1+2^(4*k^2)*(k+1)^5)*(n+1)^20 := by
  sorry

end QuartetThresholdChallenge
