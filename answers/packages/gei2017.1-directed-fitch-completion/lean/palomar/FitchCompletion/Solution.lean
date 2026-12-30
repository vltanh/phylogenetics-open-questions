module

public import FitchCompletion.LinearScale
public import FitchCompletion.Search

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
  exact FitchCompletion.deepest_mark_characterization T y

theorem anchor_chain {V : Type} (T : MarkedTree V) (a : V) :
    ∃ r : V → Nat, ∀ x y, x ≠ a → y ≠ a →
      ¬ T.arc a x → ¬ T.arc a y → T.arc x y → r x < r y := by
  exact FitchCompletion.anchor_chain T a

theorem missing_trans {V : Type} {H : Digraph V} (h : Fitch H) {a b c : V}
    (u : ¬H a b) (v : ¬H b c) : ¬H a c := by
  exact FitchCompletion.missing_trans h u v

theorem spine_prescribed {V : Type} [Fintype V]
    (r : V → ℕ) (s : V → Bool) :
    ∃ T : MarkedTree V, ∀ x y, T.arc x y ↔ x ≠ y ∧ (s y = true → r x < r y) := by
  exact FitchCompletion.spine_prescribed r s

theorem tournament_input {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G) :
    Tournament (@amplify n M G) := by
  exact FitchCompletion.tournament_input G hT

theorem vertex_certificate (n M : Nat) :
    (vertices n M).length = n+M ∧ (vertices n M).Nodup ∧
      ∀ x : Fin n ⊕ Fin M, x ∈ vertices n M := by
  exact FitchCompletion.vertex_certificate n M

theorem forward_realization {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧
      (∀ x y, amplify G x y → H x y) ∧
      blockCost (vertices n M) (vertices n M) (amplify G) H ≤
        n*n+M*(n-selectedCount S) := by
  exact FitchCompletion.forward_realization G hT S r hr

theorem efficient_forward {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧
      (∀ x y, amplify G x y → H x y) ∧
      blockCost (vertices n M) (vertices n M) (amplify G) H ≤
        (M + 2*n)*(n-selectedCount S) := by
  exact FitchCompletion.efficient_forward G hT S r hr

theorem completion_extract {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      M*(n-selectedCount S) ≤ blockCost (vertices n M) (vertices n M) (amplify G) H := by
  exact FitchCompletion.completion_extract G H hF hsuper hM

theorem reduction_iff {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hk : k ≤ n) (hM : n*n < M) :
    TransitiveSubset G k ↔ Completion (@amplify n M G) (M*(n-k)+n*n) := by
  exact FitchCompletion.reduction_iff G hT k hk hM

theorem quadratic_reduction {n : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (k : Nat) (hk : k ≤ n) :
    TransitiveSubset G k ↔
      Completion (@amplify n (n*n+1) G) ((n*n+1)*(n-k)+n*n) := by
  exact FitchCompletion.quadratic_reduction G hT k hk

theorem approximation_transfer {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hscale : t*(n*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*(M*p+n*n)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t*p+1) := by
  exact FitchCompletion.approximation_transfer G H hF hsuper hM p a q t hscale hcost

theorem approximation_ratio {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hp : 0 < p) (hscale : t*(n*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*(M*p+n*n)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t+1)*p := by
  exact FitchCompletion.approximation_ratio G H hF hsuper hM p a q t hp hscale hcost

theorem linear_transfer {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hscale : t*(2*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*((M+2*n)*p)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t+1)*p := by
  exact FitchCompletion.linear_transfer G H hF hsuper hM p a q t hscale hcost

theorem largest_sub {V : Type} {F H : Digraph V}
    (ok : Fitch H) (sub : Included H F) :
    Included H (closedGraph F) := by
  exact FitchCompletion.largest_sub ok sub

theorem closed_fitch {V : Type} {F : Digraph V} [Fintype V]
    (h : Comparable F) : Fitch (closedGraph F) := by
  exact FitchCompletion.closed_fitch h

theorem oriented_comparable {V : Type} {F : Digraph V}
    (h : Oriented F) : Comparable F := by
  exact FitchCompletion.oriented_comparable h

theorem ordered_deletion {V : Type} [Fintype V]
    (F : Digraph V) (h : Comparable F) (k : ℕ) :
    Deletion F k ↔ deletions F (closedGraph F) ≤ k := by
  exact FitchCompletion.ordered_deletion F h k

theorem forest_iff {V : Type} [Fintype V]
    (H : Digraph V) : Fitch H ↔ ForestRelation (nonarcs H) := by
  exact FitchCompletion.forest_iff H

theorem branch_rule {V : Type} [Fintype V] {R : Digraph V} {a b c : V}
    (G : Digraph V) (k : ℕ) (p : R a b) (q : R a c) :
    accepts G R k ↔ accepts G (coarsen R b c) k ∨ accepts G (coarsen R c b) k := by
  exact FitchCompletion.branch_rule G k p q

theorem terminal_rule {V : Type} [Fintype V] {G R : Digraph V} {k : ℕ}
    (h : ForestRelation R) (base : Included (nonarcs G) R) :
    accepts G R k ↔ deletions G (nonarcs R) ≤ k := by
  exact FitchCompletion.terminal_rule h base

theorem search_progress {V : Type} [Fintype V] {G R : Digraph V} {b c : V}
    (base : Included (nonarcs G) R) (h : ¬ R b c) :
    deletions G (nonarcs R) < deletions G (nonarcs (coarsen R b c)) := by
  exact FitchCompletion.search_progress base h

theorem deletion_search {V : Type} [Fintype V]
    (G : Digraph V) (k : ℕ) :
    search G k (k+1) (nonarcPath G) ↔ Deletion G k := by
  exact FitchCompletion.deletion_search G k

theorem input_structure {n : ℕ}
    (G : Matrix n) :
    (∀ x, ¬ deletionInput G x x) ∧ Semicomplete (deletionInput G) := by
  exact FitchCompletion.input_structure G

theorem fit_sub {n : ℕ}
    (G : Matrix n) (p : Layout n) :
    Included (fit G p) (deletionInput G) := by
  exact FitchCompletion.fit_sub G p

theorem fit_fitch {n : ℕ}
    (G : Matrix n) (p : Layout n) : Fitch (fit G p) := by
  exact FitchCompletion.fit_fitch G p

theorem original_order {n : ℕ} {G : Matrix n}
    {H : Digraph (Vertex n)} (ok : Fitch H)
    (sub : Included H (deletionInput G)) :
    ∃ p : Layout n, ∀ i j, H (.inl i) (.inl j) → (p i).val < (p j).val := by
  exact FitchCompletion.original_order ok sub

theorem fit_dominates {n : ℕ} {G : Matrix n}
    {H : Digraph (Vertex n)} (ok : Fitch H)
    (sub : Included H (deletionInput G)) :
    ∃ p : Layout n, Included H (fit G p) := by
  exact FitchCompletion.fit_dominates ok sub

theorem fit_identity {n : ℕ} {G : Matrix n}
    (h : Loopless G) (p : Layout n) :
    deletions (deletionInput G) (fit G p) = fixedCost G + lengthSum G p := by
  exact FitchCompletion.fit_identity h p

theorem wire_cost {n : ℕ} {G : Matrix n}
    (h : Undirected G) (p : Layout n) :
    lengthSum G p = ∑ i, ∑ j, wire G p i j := by
  exact FitchCompletion.wire_cost h p

theorem deletion_iff {n : ℕ}
    (G : Matrix n) (h : Loopless G) (k : ℕ) :
    Deletion (deletionInput G) (fixedCost G + k) ↔ arrangement G k := by
  exact FitchCompletion.deletion_iff G h k

theorem linear_iff {n : ℕ}
    (G : Matrix n) (h : Undirected G) (k : ℕ) :
    Deletion (deletionInput G) (fixedCost G + k) ↔ linearArrangement G k := by
  exact FitchCompletion.linear_iff G h k

end FitchCompletionChallenge
