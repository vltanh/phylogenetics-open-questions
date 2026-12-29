module

public import FitchCompletion.SearchDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace FitchCompletionChallenge
open FitchCompletion
open Finset
open scoped Classical

theorem deepest_mark_characterization {V : Type} (T : MarkedTree V) (y : V) :
    ∃ q : List Nat, q <+: T.path y ∧ (q = [] ∨ q ∈ T.marks) ∧
      (∀ p ∈ T.marks, p <+: T.path y → p <+: q) ∧
      ∀ x, T.arc x y ↔ x ≠ y ∧ ¬ q <+: T.path x := by
  sorry

theorem anchor_chain {V : Type} (T : MarkedTree V) (a : V) :
    ∃ r : V → Nat, ∀ x y, x ≠ a → y ≠ a →
      ¬ T.arc a x → ¬ T.arc a y → T.arc x y → r x < r y := by
  sorry

theorem missing_trans {V : Type} {H : Digraph V} (h : Fitch H) {a b c : V}
    (u : ¬H a b) (v : ¬H b c) : ¬H a c := by
  sorry

theorem spine_prescribed {V : Type} [Fintype V]
    (r : V → ℕ) (s : V → Bool) :
    ∃ T : MarkedTree V, ∀ x y, T.arc x y ↔ x ≠ y ∧ (s y = true → r x < r y) := by
  sorry

theorem tournament_input {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G) :
    Tournament (@amplify n M G) := by
  sorry

theorem vertex_certificate (n M : Nat) :
    (vertices n M).length = n+M ∧ (vertices n M).Nodup ∧
      ∀ x : Fin n ⊕ Fin M, x ∈ vertices n M := by
  sorry

theorem forward_realization {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧
      (∀ x y, amplify G x y → H x y) ∧
      blockCost (vertices n M) (vertices n M) (amplify G) H ≤
        n*n+M*(n-selectedCount S) := by
  sorry

theorem efficient_forward {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧
      (∀ x y, amplify G x y → H x y) ∧
      blockCost (vertices n M) (vertices n M) (amplify G) H ≤
        (M + 2*n)*(n-selectedCount S) := by
  sorry

theorem completion_extract {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      M*(n-selectedCount S) ≤ blockCost (vertices n M) (vertices n M) (amplify G) H := by
  sorry

theorem reduction_iff {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hk : k ≤ n) (hM : n*n < M) :
    TransitiveSubset G k ↔ Completion (@amplify n M G) (M*(n-k)+n*n) := by
  sorry

theorem quadratic_reduction {n : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hk : k ≤ n) :
    TransitiveSubset G k ↔
      Completion (@amplify n (n*n+1) G) ((n*n+1)*(n-k)+n*n) := by
  sorry

theorem approximation_transfer {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hscale : t*(n*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*(M*p+n*n)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t*p+1) := by
  sorry

theorem approximation_ratio {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hp : 0 < p) (hscale : t*(n*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*(M*p+n*n)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t+1)*p := by
  sorry

theorem linear_transfer {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hscale : t*(2*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*((M+2*n)*p)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t+1)*p := by
  sorry

theorem largest_sub {V : Type} {F H : Digraph V}
    (ok : Fitch H) (sub : Included H F) :
    Included H (closedGraph F) := by
  sorry

theorem closed_fitch {V : Type} {F : Digraph V} [Fintype V]
    (h : Comparable F) : Fitch (closedGraph F) := by
  sorry

theorem oriented_comparable {V : Type} {F : Digraph V}
    (h : Oriented F) : Comparable F := by
  sorry

theorem ordered_deletion {V : Type} [Fintype V]
    (F : Digraph V) (h : Comparable F) (k : ℕ) :
    Deletion F k ↔ deletions F (closedGraph F) ≤ k := by
  sorry

theorem forest_iff {V : Type} [Fintype V]
    (H : Digraph V) : Fitch H ↔ ForestRelation (nonarcs H) := by
  sorry

theorem branch_rule {V : Type} [Fintype V] {R : Digraph V} {a b c : V}
    (G : Digraph V) (k : ℕ) (p : R a b) (q : R a c) :
    accepts G R k ↔ accepts G (coarsen R b c) k ∨ accepts G (coarsen R c b) k := by
  sorry

theorem terminal_rule {V : Type} [Fintype V] {G R : Digraph V} {k : ℕ}
    (h : ForestRelation R) (base : Included (nonarcs G) R) :
    accepts G R k ↔ deletions G (nonarcs R) ≤ k := by
  sorry

theorem search_progress {V : Type} [Fintype V] {G R : Digraph V} {b c : V}
    (base : Included (nonarcs G) R) (h : ¬ R b c) :
    deletions G (nonarcs R) < deletions G (nonarcs (coarsen R b c)) := by
  sorry

theorem deletion_search {V : Type} [Fintype V]
    (G : Digraph V) (k : ℕ) :
    search G k (k+1) (nonarcPath G) ↔ Deletion G k := by
  sorry

theorem input_structure {n : ℕ}
    (G : Matrix n) :
    (∀ x, ¬ deletionInput G x x) ∧ Semicomplete (deletionInput G) := by
  sorry

theorem fit_sub {n : ℕ}
    (G : Matrix n) (p : Layout n) :
    Included (fit G p) (deletionInput G) := by
  sorry

theorem fit_fitch {n : ℕ}
    (G : Matrix n) (p : Layout n) : Fitch (fit G p) := by
  sorry

theorem original_order {n : ℕ} {G : Matrix n}
    {H : Digraph (Vertex n)} (ok : Fitch H)
    (sub : Included H (deletionInput G)) :
    ∃ p : Layout n, ∀ i j, H (.inl i) (.inl j) → (p i).val < (p j).val := by
  sorry

theorem fit_dominates {n : ℕ} {G : Matrix n}
    {H : Digraph (Vertex n)} (ok : Fitch H)
    (sub : Included H (deletionInput G)) :
    ∃ p : Layout n, Included H (fit G p) := by
  sorry

theorem fit_identity {n : ℕ} {G : Matrix n}
    (h : Loopless G) (p : Layout n) :
    deletions (deletionInput G) (fit G p) = fixedCost G + lengthSum G p := by
  sorry

theorem wire_cost {n : ℕ} {G : Matrix n}
    (h : Undirected G) (p : Layout n) :
    lengthSum G p = ∑ i, ∑ j, wire G p i j := by
  sorry

theorem deletion_iff {n : ℕ}
    (G : Matrix n) (h : Loopless G) (k : ℕ) :
    Deletion (deletionInput G) (fixedCost G + k) ↔ arrangement G k := by
  sorry

theorem linear_iff {n : ℕ}
    (G : Matrix n) (h : Undirected G) (k : ℕ) :
    Deletion (deletionInput G) (fixedCost G + k) ↔ linearArrangement G k := by
  sorry

end FitchCompletionChallenge
