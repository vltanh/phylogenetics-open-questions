module

public import MissingSeparators.CountDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace MissingSeparatorsChallenge
open MissingSeparators
open Finset
open scoped Classical

theorem full_criterion {V : Type} {R : V → V → Prop}
    (symm : ∀ a b, R a b → R b a) (S : Set V) (s t : V) :
    MinimalSeparator R S s t ↔
      s ∉ S ∧ t ∉ S ∧ ¬Avoid R S s t ∧ FullAt R S s ∧ FullAt R S t := by
  sorry

theorem split_iff {A C B : Type} {M : A → C → Option B} {S : Set (C × B)} {x y : C × B}
    (h : MinimalSeparator (Cooccurs M) S x y) (z : C × B) :
    Split M (touches M S x) z ↔ z ∈ S := by
  sorry

theorem encode_rows {A C B : Type} {M : A → C → Option B} {S : Set (C × B)}
    {c : C} (out : ∀ b, (c,b) ∉ S) (x : C × B) :
    ∃ f : Block M c → Bool, ∀ r, f (blockAt M c r) = true ↔ touches M S x r := by
  sorry

theorem local_coverage {A C B : Type} {M : A → C → Option B} {x y : C × B} [Fintype A] [Fintype C] [Fintype B] {U : Finset (C × B)}
    (D : Finset C) (size : U.card < D.card)
    (h : MinimalSeparator (Cooccurs M) (U : Set (C × B)) x y) :
    U ∈ D.biUnion (candidates M) := by
  sorry

theorem local_iff {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (D : Finset C) (U : Finset (C × B)) :
    U ∈ limited M D ↔ U.card < D.card ∧ requested M U := by
  sorry

theorem enumeration_iff {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (U : Finset (C × B)) :
    U ∈ listed M ↔ requested M U := by
  sorry

theorem candidate_count {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (c : C) :
    (candidates M c).card ≤ 2 ^ (arity M c + holes M c) := by
  sorry

theorem local_count {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (D : Finset C) :
    (limited M D).card ≤ ∑ c ∈ D, 2 ^ (arity M c + holes M c) := by
  sorry

theorem all_count {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) :
    (listed M).card ≤ (allCandidates M).card ∧
    (allCandidates M).card ≤ ∑ c, 2 ^ (arity M c + holes M c) := by
  sorry

theorem uniform_bound {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (k h : ℕ)
    (left : ∀ c, arity M c ≤ k) (right : ∀ c, holes M c ≤ h) :
    (listed M).card ≤ Fintype.card C * 2 ^ (k+h) := by
  sorry

theorem column_card (n : ℕ) : Fintype.card (Column n) = 2 * n + 2 := by
  sorry

theorem row_card (n : ℕ) : Fintype.card (Row n) = 5 * n + 2 := by
  sorry

theorem both_states_observed {n : ℕ}
    (c : Column n) (b : Bool) :
    ∃ r : Row n, matrix r c = some b := by
  sorry

theorem row_support_two {n : ℕ}
    (r : Row n) : (observedColumns r).card = 2 := by
  sorry

theorem matrix_injective {n : ℕ}
    : Function.Injective (matrix (n := n)) := by
  sorry

theorem piAdj_iff {n : ℕ}
    (u v : Vertex n) : piAdj u v ↔ expandedAdj u v := by
  sorry

theorem piAdj_connected {n : ℕ}
    (hn : 1 ≤ n) (u v : Vertex n) :
    Avoid piAdj (∅ : Set (Vertex n)) u v := by
  sorry

theorem convex_star_completion (n : ℕ) : ConvexStarCompletion n := by
  sorry

theorem star_model (n : ℕ) :
    (SimpleGraph.starGraph (none : StarVertex n)).IsTree ∧
    (∀ x y, (SimpleGraph.starGraph (none : StarVertex n)).Adj x y ↔ starAdj x y) ∧
    (∀ x, (SimpleGraph.starGraph (none : StarVertex n)).degree x = 1 ↔ ∃ r : Row n, x = some r) ∧
    ConvexStarCompletion n := by
  sorry

theorem separation_iff {n : ℕ}
    (S : Set (Vertex n))
    (hs : (Column.source, false) ∉ S) (ht : (Column.target, false) ∉ S) :
    ¬Avoid piAdj S (Column.source, false) (Column.target, false) ↔
      ∀ i : Fin n, (Column.left i, false) ∈ S ∨ (Column.right i, false) ∈ S := by
  sorry

theorem minimal_iff_choice {n : ℕ}
    (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source, false) (Column.target, false) ↔
      ∃ f : Fin n → Bool, S = cut f := by
  sorry

theorem cut_injective {n : ℕ}
    : Function.Injective (cut (n := n)) := by
  sorry

theorem separator_family_card (n : ℕ) : (separatorFamily n).card = 2 ^ n := by
  sorry

theorem family_sound {n : ℕ}
    (S : Finset (Vertex n)) (hS : S ∈ separatorFamily n) :
    Legal (S : Set (Vertex n)) ∧
      MinimalSeparator piAdj (S : Set (Vertex n))
        (Column.source, false) (Column.target, false) := by
  sorry

theorem cutFin_card {n : ℕ}
    (f : Fin n → Bool) : (cutFin f).card = n := by
  sorry

theorem mono_cut {n : ℕ}
    (f : Fin n → Bool) :
    MinimalSeparator piAdj (cut f) (Column.source,false) (Column.source,true) := by
  sorry

theorem mono_iff {n : ℕ}
    (hn : 1 ≤ n) (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source,false) (Column.source,true) ↔
      S = {(Column.target,false)} ∨ ∃ f, S = cut f := by
  sorry

theorem mono_family {n : ℕ}
    (hn : 1 ≤ n) (U : Finset (Vertex n)) :
    U ∈ monoFamily n ↔ Legal (U : Set (Vertex n)) ∧
      MinimalSeparator piAdj (U : Set (Vertex n)) (Column.source,false) (Column.source,true) := by
  sorry

theorem mono_small {n : ℕ}
    (hn : 1 ≤ n) (U : Finset (Vertex n)) (h : U ∈ monoFamily n) :
    U.card < Fintype.card (Column n) := by
  sorry

theorem mono_size (n : ℕ) : (monoFamily n).card = 2 ^ n + 1 := by
  sorry

theorem cut_solution {n : ℕ}
    (hn : 1 ≤ n) (f : Fin n → Bool) : MSPN (solution f) := by
  sorry

theorem cut_essential {n : ℕ}
    (hn : 1 ≤ n) (f : Fin n → Bool) : essential (solution f) := by
  sorry

theorem solution_injective {n : ℕ}
    : Function.Injective (solution (n := n)) := by
  sorry

theorem cross_iff {n : ℕ}
    (f g : Fin n → Bool) :
    Cross piAdj (cut f) (cut g) ↔ opposed f g := by
  sorry

theorem cross_count (n : ℕ) :
    (crossingPairs n).card + 2 * 3^n = 4^n + 2^n := by
  sorry

theorem matrix_listed {n : ℕ}
    (hn : 1 ≤ n) :
    monoFamily n ⊆ listed (@matrix n) := by
  sorry

theorem output_size {n : ℕ}
    (hn : 1 ≤ n) :
    2 ^ n + 1 ≤ (listed (@matrix n)).card := by
  sorry

theorem powers_win (a d n : ℕ) (big : (d+1)*(a*(d+1)^d) ≤ n) :
    a * (n+1)^d < 2^n := by
  sorry

theorem obstruction (a d : ℕ) :
    ∃ N, ∀ n ≥ N, a * (n+1)^d < (listed (@matrix n)).card := by
  sorry

theorem no_complete_bound (a : ℕ) :
    ∃ N, ∀ n ≥ N, a * completeBound n < (listed (@matrix n)).card := by
  sorry

end MissingSeparatorsChallenge
