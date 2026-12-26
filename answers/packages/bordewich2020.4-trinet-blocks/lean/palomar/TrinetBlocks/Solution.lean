module
public import TrinetBlocks.Results

public noncomputable section

namespace TrinetBlocksChallenge
open TrinetBlocks

theorem trace_state {X : Finset Nat} {d : Tree} (hd : State X d) (Y : Finset Nat) :
    State (X ∩ Y) (trace Y d) := by
  exact TrinetBlocks.trace_state hd Y

theorem trace_comp (d : Tree) (A B : Finset Nat) :
    trace B (trace A d) = trace (A ∩ B) d := by
  exact TrinetBlocks.trace_comp d A B

theorem decode_ordinary {X : Finset Nat} {d : Tree} (hd : State X d) : Ordinary X (decode d) := by
  exact TrinetBlocks.decode_ordinary hd

theorem ordinary_code {X : Finset Nat} {t : Tree} (h : Ordinary X t) : State X t ∧ decode t = t := by
  exact TrinetBlocks.ordinary_code h

theorem key_eq_codeIso (a b : Tree) : key a = key b ↔ CodeIso a b := by
  exact TrinetBlocks.key_eq_codeIso a b

theorem decode_trace {X : Finset Nat} {d : Tree} (_hd : State X d) (Y : Finset Nat) :
    decode (trace Y d) = restrictOrd Y (decode d) := by
  exact TrinetBlocks.decode_trace _hd Y

theorem decoded_graph_trace_of_ordinary_restriction
    (ordinaryRestriction : ∀ {X Y : Finset Nat} {n : Tree}, Ordinary X n → Y.Nonempty → Y ⊆ X →
      CleanRestriction (expand n) Y (expand (restrictOrd Y n)))
    {X Y : Finset Nat} {d : Tree} (hd : State X d) (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand (decode d)) Y (expand (decode (trace Y d))) := by
  exact TrinetBlocks.decoded_graph_trace_of_ordinary_restriction ordinaryRestriction hd hy hsub

theorem separator_necessary {X Y : Finset Nat} {p q d : Tree}
    (hp : trace X d = p) (hq : trace Y d = q) :
    trace (X ∩ Y) p = trace (X ∩ Y) q := by
  exact TrinetBlocks.separator_necessary hp hq

theorem separator_extension_disjoint {X Y : Finset Nat} {p q : Tree}
    (hp : State X p) (hq : State Y q) (hxy : Disjoint X Y) :
    ∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q := by
  exact TrinetBlocks.separator_extension_disjoint hp hq hxy

theorem separator_extension_singleton {X Y : Finset Nat} {x : ℕ} {p q : Tree}
    (hp : State X p) (hq : State Y q) (hxy : X ∩ Y = {x}) :
    ∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q := by
  exact TrinetBlocks.separator_extension_singleton hp hq hxy

theorem shared_binet : key (restrictOrd {0,1} (attachment 0 1 2)) =
    key (restrictOrd {0,1} (attachment 1 0 3)) := by
  exact TrinetBlocks.shared_binet

theorem opposite_orders : ¬ ∃ n, Ordinary {0,1,2,3} n ∧
    key (restrictOrd {0,1,2} n) = key (attachment 0 1 2) ∧
    key (restrictOrd {0,1,3} n) = key (attachment 1 0 3) := by
  exact TrinetBlocks.opposite_orders

theorem bag_optimum_of_separator_extension (glue : SeparatorExtension)
    (t : Bags) (ht : Valid t) {p : Tree} (hp : State (rootBag t) p) :
    (∃ d, State (allTaxa t) d ∧ trace (rootBag t) d = p ∧
      score (allConstraints t) (decode d) = value t p) ∧
    (∀ d, State (allTaxa t) d → trace (rootBag t) d = p →
      score (allConstraints t) (decode d) ≤ value t p) := by
  exact TrinetBlocks.bag_optimum_of_separator_extension glue t ht hp

theorem weighted_witness_of_separator_extension (glue : SeparatorExtension) (t : Bags) (ht : Valid t) :
    ∃ n, Ordinary (allTaxa t) n ∧ score (allConstraints t) n = optimum t ∧
      ∀ m, Ordinary (allTaxa t) m → score (allConstraints t) m ≤ optimum t := by
  exact TrinetBlocks.weighted_witness_of_separator_extension glue t ht

theorem edge_comparisons (b : Nat) (sizes : List (Nat × Nat))
    (h : ∀ e ∈ sizes, e.1 ≤ stateBound b ∧ e.2 ≤ stateBound b) :
    (sizes.map (fun e => e.1 * e.2)).sum ≤ comparisonsBound b sizes.length := by
  exact TrinetBlocks.edge_comparisons b sizes h

theorem incidence_bag_size (scopes : Nat → Finset Nat) (bag : Finset (Nat ⊕ Nat)) (r : Nat)
    (h : ∀ i, Sum.inr i ∈ bag → (scopes i).card ≤ r) :
    (toPrimal scopes bag).card ≤ max 1 r * bag.card := by
  exact TrinetBlocks.incidence_bag_size scopes bag r h

theorem incidence_decomposition {k : Nat} (parent : Fin k → Fin k)
    (earlier : ∀ i, 0 < i.val → (parent i).val < i.val)
    (bag : Fin k → Finset (Nat ⊕ Nat)) (scopes : Nat → Finset Nat)
    (hr : Running parent bag)
    (edge : ∀ j i x, Sum.inr i ∈ bag j → x ∈ scopes i →
      ∃ t, Sum.inr i ∈ bag t ∧ Sum.inl x ∈ bag t) :
    Running parent (fun t => toPrimal scopes (bag t)) ∧
    ∀ j i, Sum.inr i ∈ bag j → scopes i ⊆ toPrimal scopes (bag j) := by
  exact TrinetBlocks.incidence_decomposition parent earlier bag scopes hr edge

theorem state_growth (b : Nat) : stateBound b ≤ (576 * (b+1))^b := by
  exact TrinetBlocks.state_growth b

theorem feasible_iff_of_separator_extension (glue : SeparatorExtension) (t : Bags) (ht : Valid t)
    (hpos : ∀ c ∈ allConstraints t, 0 < c.weight) :
    (∃ n, Ordinary (allTaxa t) n ∧ ∀ c ∈ allConstraints t,
      key (restrictOrd c.scope n) = key c.target) ↔
    optimum t = ((allConstraints t).map Constraint.weight).sum := by
  exact TrinetBlocks.feasible_iff_of_separator_extension glue t ht hpos

end TrinetBlocksChallenge
