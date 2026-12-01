module
public import TrinetBlocks.Results
public section
noncomputable section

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

theorem ordinary_code {X : Finset Nat} {n : Tree} (hn : Ordinary X n) :
    State X n ∧ decode n = n := by
  exact TrinetBlocks.ordinary_code hn

theorem level_one_grammar (g : DAG) (X : Finset Nat) (hx : X.Nonempty) :
    LevelOne g X ↔ ∃ n, Ordinary X n ∧ Iso (expand n) g := by
  exact TrinetBlocks.level_one_grammar g X hx

theorem network_key {X : Finset Nat} {m n : Tree} (hm : Ordinary X m) (hn : Ordinary X n) :
    key m = key n ↔ Iso (expand m) (expand n) := by
  exact TrinetBlocks.network_key hm hn

theorem graph_restriction {X Y : Finset Nat} {n : Tree} (hn : Ordinary X n)
    (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand n) Y (expand (restrictOrd Y n)) := by
  exact TrinetBlocks.graph_restriction hn hy hsub

theorem decode_trace {X : Finset Nat} {d : Tree} (hd : State X d) (Y : Finset Nat) :
    decode (trace Y d) = restrictOrd Y (decode d) := by
  exact TrinetBlocks.decode_trace hd Y

theorem decoded_graph_trace {X Y : Finset Nat} {d : Tree} (hd : State X d)
    (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand (decode d)) Y (expand (decode (trace Y d))) := by
  exact TrinetBlocks.decoded_graph_trace hd hy hsub

theorem amalgamate_exists {X Y : Finset Nat} {p q : Tree} (hp : State X p) (hq : State Y q)
    (hs : trace (X ∩ Y) p = trace (X ∩ Y) q) :
    ∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q := by
  exact TrinetBlocks.amalgamate_exists hp hq hs

theorem amalgamate_iff {X Y : Finset Nat} {p q : Tree} (hp : State X p) (hq : State Y q) :
    (∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q) ↔
      trace (X ∩ Y) p = trace (X ∩ Y) q := by
  exact TrinetBlocks.amalgamate_iff hp hq

theorem shared_binet : key (restrictOrd {0,1} (attachment 0 1 2)) =
    key (restrictOrd {0,1} (attachment 1 0 3)) := by
  exact TrinetBlocks.shared_binet

theorem opposite_orders : ¬ ∃ n, Ordinary {0,1,2,3} n ∧
    key (restrictOrd {0,1,2} n) = key (attachment 0 1 2) ∧
    key (restrictOrd {0,1,3} n) = key (attachment 1 0 3) := by
  exact TrinetBlocks.opposite_orders

theorem bag_optimum (t : Bags) (ht : Valid t) {p : Tree} (hp : State (rootBag t) p) :
    (∃ d, State (allTaxa t) d ∧ trace (rootBag t) d = p ∧
      score (allConstraints t) (decode d) = value t p) ∧
    (∀ d, State (allTaxa t) d → trace (rootBag t) d = p →
      score (allConstraints t) (decode d) ≤ value t p) := by
  exact TrinetBlocks.bag_optimum t ht hp

theorem state_count (X : Finset Nat) : ∃ states : Finset Tree,
    (∀ d, d ∈ states ↔ State X d) ∧ states.card ≤ stateBound X.card := by
  exact TrinetBlocks.state_count X

theorem weighted_witness (t : Bags) (ht : Valid t) :
    ∃ n, Ordinary (allTaxa t) n ∧ score (allConstraints t) n = optimum t ∧
      ∀ m, Ordinary (allTaxa t) m → score (allConstraints t) m ≤ optimum t := by
  exact TrinetBlocks.weighted_witness t ht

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

theorem feasible_iff (t : Bags) (ht : Valid t)
    (hpos : ∀ c ∈ allConstraints t, 0 < c.weight) :
    (∃ n, Ordinary (allTaxa t) n ∧ ∀ c ∈ allConstraints t,
      key (restrictOrd c.scope n) = key c.target) ↔
    optimum t = ((allConstraints t).map Constraint.weight).sum := by
  exact TrinetBlocks.feasible_iff t ht hpos

end TrinetBlocksChallenge
