module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Lean.Elab.Tactic.Omega

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace DistinctPhylogeny

abbrev Data (R C : Type*) := C → R → Bool

def DistinctRows {R C : Type*} (M : Data R C) : Prop :=
  Function.Injective (fun r => fun c => M c r)

def support {R C : Type*} [Fintype R] (M : Data R C) (c : C) : Finset R :=
  Finset.univ.filter (fun r => M c r = true)

def Compatible {R C : Type*} [Fintype R] (M : Data R C) : Prop :=
  ∀ c d, support M c ⊆ support M d ∨ support M d ⊆ support M c ∨
    Disjoint (support M c) (support M d)

def input {R C : Type*} (M : Data R C) (p : C × R) : Bool := M p.1 p.2

def flip {R C : Type*} [DecidableEq R] [DecidableEq C]
    (M : Data R C) (p : C × R) : Data R C :=
  fun c r => if (c, r) = p then !(M c r) else M c r

inductive QueryTree (Q : Type*) where
  | answer : Bool → QueryTree Q
  | query : Q → QueryTree Q → QueryTree Q → QueryTree Q

namespace QueryTree

def eval {Q : Type*} (T : QueryTree Q) (x : Q → Bool) : Bool :=
  match T with
  | .answer b => b
  | .query p f t => if x p then eval t x else eval f x

def probes {Q : Type*} [DecidableEq Q] (T : QueryTree Q) (x : Q → Bool) : Finset Q :=
  match T with
  | .answer _ => ∅
  | .query p f t => insert p (if x p then probes t x else probes f x)

end QueryTree

def Correct {R C : Type*} [Fintype R] (T : QueryTree (C × R)) : Prop :=
  ∀ M : Data R C, DistinctRows M → (T.eval (input M) = true ↔ Compatible M)

def PositiveCertificate {R C : Type*} [Fintype R]
    (M : Data R C) (S : Finset (C × R)) : Prop :=
  ∀ N : Data R C, DistinctRows N →
    (∀ p ∈ S, input M p = input N p) → Compatible N

abbrev Rows (k : ℕ) := Fin (k + 3)
abbrev Cols (k e : ℕ) := Fin (k + 2) ⊕ Fin e

def cut {k e : ℕ} (c : Cols k e) : ℕ :=
  match c with
  | .inl j => j.val
  | .inr _ => 0

def staircase (k e : ℕ) : Data (Rows k) (Cols k e) :=
  fun c r => decide (r.val ≤ cut c)

def Critical {k e : ℕ} (p : Cols k e × Rows k) : Prop :=
  (2 ≤ cut p.1 ∧ p.2.val < cut p.1) ∨ cut p.1 + 1 < p.2.val

instance {k e : ℕ} (p : Cols k e × Rows k) : Decidable (Critical p) := by
  unfold Critical
  infer_instance

def criticalCells (k e : ℕ) : Finset (Cols k e × Rows k) :=
  Finset.univ.filter Critical

def errorSeeds {S Q : Type*} [Fintype S]
    (F : S → QueryTree Q) (x : Q → Bool) (b : Bool) : Finset S :=
  Finset.univ.filter (fun s => (F s).eval x ≠ b)

def totalProbes {S Q : Type*} [Fintype S] [DecidableEq Q]
    (F : S → QueryTree Q) (x : Q → Bool) : ℕ :=
  ∑ s, ((F s).probes x).card

def ErrorBound {S R C : Type*} [Fintype S] [Fintype R]
    (F : S → QueryTree (C × R)) (err : ℕ) : Prop :=
  ∀ M : Data R C, DistinctRows M → ∀ b : Bool,
    (b = true ↔ Compatible M) → (errorSeeds F (input M) b).card ≤ err

end DistinctPhylogeny
-- END SHARED DEFINITIONS

namespace DistinctPhylogenyChallenge
open DistinctPhylogeny

theorem staircase_hard_family (k e : ℕ) :
    DistinctRows (staircase k e) ∧ Compatible (staircase k e) ∧
      (criticalCells k e).card + 1 = (k + 2 + e) * (k + 1) ∧
      ∀ p ∈ criticalCells k e,
        DistinctRows (flip (staircase k e) p) ∧ ¬Compatible (flip (staircase k e) p) := by
  sorry

theorem certificate_lower_bound (k e : ℕ) (S : Finset (Cols k e × Rows k))
    (hS : PositiveCertificate (staircase k e) S) :
    (k + 2 + e) * (k + 1) ≤ S.card + 1 := by
  sorry

theorem deterministic_lower_bound (k e : ℕ) (T : QueryTree (Cols k e × Rows k))
    (hT : Correct T) :
    (k + 2 + e) * (k + 1) ≤ (T.probes (input (staircase k e))).card + 1 := by
  sorry

theorem deterministic_uniform_lower_bound (k e : ℕ)
    (T : QueryTree (Cols k e × Rows k)) (hT : Correct T) :
    (k + 3) * (k + 2 + e) ≤ 6 * (T.probes (input (staircase k e))).card := by
  sorry

theorem randomized_lower_bound {S : Type*} [Fintype S] (k e err : ℕ)
    (F : S → QueryTree (Cols k e × Rows k)) (hF : ErrorBound F err) :
    Fintype.card S * ((k + 2 + e) * (k + 1) - 1) ≤
      totalProbes F (input (staircase k e)) +
        (err + err) * ((k + 2 + e) * (k + 1) - 1) := by
  sorry

theorem randomized_one_third_lower_bound {S : Type*} [Fintype S] (k e err : ℕ)
    (F : S → QueryTree (Cols k e × Rows k)) (hF : ErrorBound F err)
    (herr : 3 * err ≤ Fintype.card S) :
    Fintype.card S * ((k + 2 + e) * (k + 1) - 1) ≤
      3 * totalProbes F (input (staircase k e)) := by
  sorry

theorem distinct_compatible_dimension {R C : Type*} [Fintype R] [Fintype C]
    (M : Data R C) (hM : Compatible M) (hd : DistinctRows M) :
    Fintype.card R ≤ Fintype.card C + 1 := by
  sorry

theorem at_most_two_rows_compatible {R C : Type*} [Fintype R]
    (M : Data R C) (hsize : Fintype.card R ≤ 2) : Compatible M := by
  sorry

end DistinctPhylogenyChallenge
