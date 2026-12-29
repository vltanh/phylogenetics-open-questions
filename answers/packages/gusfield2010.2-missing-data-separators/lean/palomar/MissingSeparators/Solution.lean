module

public import MissingSeparators.Growth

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
  exact MissingSeparators.full_criterion symm S s t

theorem split_iff {A C B : Type} {M : A → C → Option B} {S : Set (C × B)} {x y : C × B}
    (h : MinimalSeparator (Cooccurs M) S x y) (z : C × B) :
    Split M (touches M S x) z ↔ z ∈ S := by
  exact MissingSeparators.split_iff h z

theorem encode_rows {A C B : Type} {M : A → C → Option B} {S : Set (C × B)}
    {c : C} (out : ∀ b, (c,b) ∉ S) (x : C × B) :
    ∃ f : Block M c → Bool, ∀ r, f (blockAt M c r) = true ↔ touches M S x r := by
  exact MissingSeparators.encode_rows out x

theorem local_coverage {A C B : Type} {M : A → C → Option B} {x y : C × B} [Fintype A] [Fintype C] [Fintype B] {U : Finset (C × B)}
    (D : Finset C) (size : U.card < D.card)
    (h : MinimalSeparator (Cooccurs M) (U : Set (C × B)) x y) :
    U ∈ D.biUnion (candidates M) := by
  exact MissingSeparators.local_coverage D size h

theorem local_iff {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (D : Finset C) (U : Finset (C × B)) :
    U ∈ limited M D ↔ U.card < D.card ∧ requested M U := by
  exact MissingSeparators.local_iff M D U

theorem enumeration_iff {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (U : Finset (C × B)) :
    U ∈ listed M ↔ requested M U := by
  exact MissingSeparators.enumeration_iff M U

theorem candidate_count {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (c : C) :
    (candidates M c).card ≤ 2 ^ (arity M c + holes M c) := by
  exact MissingSeparators.candidate_count M c

theorem local_count {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (D : Finset C) :
    (limited M D).card ≤ ∑ c ∈ D, 2 ^ (arity M c + holes M c) := by
  exact MissingSeparators.local_count M D

theorem all_count {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) :
    (listed M).card ≤ (allCandidates M).card ∧
    (allCandidates M).card ≤ ∑ c, 2 ^ (arity M c + holes M c) := by
  exact MissingSeparators.all_count M

theorem uniform_bound {A C B : Type} [Fintype A] [Fintype C] [Fintype B]
    (M : A → C → Option B) (k h : ℕ)
    (left : ∀ c, arity M c ≤ k) (right : ∀ c, holes M c ≤ h) :
    (listed M).card ≤ Fintype.card C * 2 ^ (k+h) := by
  exact MissingSeparators.uniform_bound M k h left right

theorem column_card (n : ℕ) : Fintype.card (Column n) = 2 * n + 2 := by
  exact MissingSeparators.column_card n

theorem row_card (n : ℕ) : Fintype.card (Row n) = 5 * n + 2 := by
  exact MissingSeparators.row_card n

theorem both_states_observed {n : ℕ}
    (c : Column n) (b : Bool) :
    ∃ r : Row n, matrix r c = some b := by
  exact MissingSeparators.both_states_observed c b

theorem row_support_two {n : ℕ}
    (r : Row n) : (observedColumns r).card = 2 := by
  exact MissingSeparators.row_support_two r

theorem matrix_injective {n : ℕ}
    : Function.Injective (matrix (n := n)) := by
  exact MissingSeparators.matrix_injective

theorem piAdj_iff {n : ℕ}
    (u v : Vertex n) : piAdj u v ↔ expandedAdj u v := by
  exact MissingSeparators.piAdj_iff u v

theorem piAdj_connected {n : ℕ}
    (hn : 1 ≤ n) (u v : Vertex n) :
    Avoid piAdj (∅ : Set (Vertex n)) u v := by
  exact MissingSeparators.piAdj_connected hn u v

theorem convex_star_completion (n : ℕ) : ConvexStarCompletion n := by
  exact MissingSeparators.convex_star_completion n

theorem star_model (n : ℕ) :
    (SimpleGraph.starGraph (none : StarVertex n)).IsTree ∧
    (∀ x y, (SimpleGraph.starGraph (none : StarVertex n)).Adj x y ↔ starAdj x y) ∧
    (∀ x, (SimpleGraph.starGraph (none : StarVertex n)).degree x = 1 ↔ ∃ r : Row n, x = some r) ∧
    ConvexStarCompletion n := by
  exact MissingSeparators.star_model n

theorem separation_iff {n : ℕ}
    (S : Set (Vertex n))
    (hs : (Column.source, false) ∉ S) (ht : (Column.target, false) ∉ S) :
    ¬Avoid piAdj S (Column.source, false) (Column.target, false) ↔
      ∀ i : Fin n, (Column.left i, false) ∈ S ∨ (Column.right i, false) ∈ S := by
  exact MissingSeparators.separation_iff S hs ht

theorem minimal_iff_choice {n : ℕ}
    (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source, false) (Column.target, false) ↔
      ∃ f : Fin n → Bool, S = cut f := by
  exact MissingSeparators.minimal_iff_choice S

theorem cut_injective {n : ℕ}
    : Function.Injective (cut (n := n)) := by
  exact MissingSeparators.cut_injective

theorem separator_family_card (n : ℕ) : (separatorFamily n).card = 2 ^ n := by
  exact MissingSeparators.separator_family_card n

theorem family_sound {n : ℕ}
    (S : Finset (Vertex n)) (hS : S ∈ separatorFamily n) :
    Legal (S : Set (Vertex n)) ∧
      MinimalSeparator piAdj (S : Set (Vertex n))
        (Column.source, false) (Column.target, false) := by
  exact MissingSeparators.family_sound S hS

theorem cutFin_card {n : ℕ}
    (f : Fin n → Bool) : (cutFin f).card = n := by
  exact MissingSeparators.cutFin_card f

theorem mono_cut {n : ℕ}
    (f : Fin n → Bool) :
    MinimalSeparator piAdj (cut f) (Column.source,false) (Column.source,true) := by
  exact MissingSeparators.mono_cut f

theorem mono_iff {n : ℕ}
    (hn : 1 ≤ n) (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source,false) (Column.source,true) ↔
      S = {(Column.target,false)} ∨ ∃ f, S = cut f := by
  exact MissingSeparators.mono_iff hn S

theorem mono_family {n : ℕ}
    (hn : 1 ≤ n) (U : Finset (Vertex n)) :
    U ∈ monoFamily n ↔ Legal (U : Set (Vertex n)) ∧
      MinimalSeparator piAdj (U : Set (Vertex n)) (Column.source,false) (Column.source,true) := by
  exact MissingSeparators.mono_family hn U

theorem mono_small {n : ℕ}
    (hn : 1 ≤ n) (U : Finset (Vertex n)) (h : U ∈ monoFamily n) :
    U.card < Fintype.card (Column n) := by
  exact MissingSeparators.mono_small hn U h

theorem mono_size (n : ℕ) : (monoFamily n).card = 2 ^ n + 1 := by
  exact MissingSeparators.mono_size n

theorem cut_solution {n : ℕ}
    (hn : 1 ≤ n) (f : Fin n → Bool) : MSPN (solution f) := by
  exact MissingSeparators.cut_solution hn f

theorem cut_essential {n : ℕ}
    (hn : 1 ≤ n) (f : Fin n → Bool) : essential (solution f) := by
  exact MissingSeparators.cut_essential hn f

theorem solution_injective {n : ℕ}
    : Function.Injective (solution (n := n)) := by
  exact MissingSeparators.solution_injective

theorem cross_iff {n : ℕ}
    (f g : Fin n → Bool) :
    Cross piAdj (cut f) (cut g) ↔ opposed f g := by
  exact MissingSeparators.cross_iff f g

theorem cross_count (n : ℕ) :
    (crossingPairs n).card + 2 * 3^n = 4^n + 2^n := by
  exact MissingSeparators.cross_count n

theorem matrix_listed {n : ℕ}
    (hn : 1 ≤ n) :
    monoFamily n ⊆ listed (@matrix n) := by
  exact MissingSeparators.matrix_listed hn

theorem output_size {n : ℕ}
    (hn : 1 ≤ n) :
    2 ^ n + 1 ≤ (listed (@matrix n)).card := by
  exact MissingSeparators.output_size hn

theorem powers_win (a d n : ℕ) (big : (d+1)*(a*(d+1)^d) ≤ n) :
    a * (n+1)^d < 2^n := by
  exact MissingSeparators.powers_win a d n big

theorem obstruction (a d : ℕ) :
    ∃ N, ∀ n ≥ N, a * (n+1)^d < (listed (@matrix n)).card := by
  exact MissingSeparators.obstruction a d

theorem no_complete_bound (a : ℕ) :
    ∃ N, ∀ n ≥ N, a * completeBound n < (listed (@matrix n)).card := by
  exact MissingSeparators.no_complete_bound a

end MissingSeparatorsChallenge
