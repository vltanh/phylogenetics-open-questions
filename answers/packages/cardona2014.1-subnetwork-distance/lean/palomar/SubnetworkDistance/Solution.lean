module
public import SubnetworkDistance.Main

@[expose] public section
namespace SubnetworkDistanceChallenge
open SubnetworkDistance
open scoped Classical

/-- Lemma 1, using one refinement per round (stabilizing can only accelerate splitting). -/
theorem split_discrete (G : Graph) (t : ℕ) (ht : 0 < t) (h : Valid G) (hc : ChildCondition G t)
    (x y : ℕ) (hx : x ∈ G.nodes) (hy : y ∈ G.nodes) :
    partitionAt G t G.nodes.card x y ↔ x = y := by
  apply SubnetworkDistance.split_discrete <;> assumption

/-- Descendant graphs preserve all hypotheses needed by the isomorphism theorem. -/
theorem cone_closed (G : Graph) (t u : ℕ) (h : Valid G) (hc : ChildCondition G t)
    (hu : u ∈ G.nodes) :
    Valid (cone G u) ∧ Rooted (cone G u) ∧ ChildCondition (cone G u) t := by
  apply SubnetworkDistance.cone_closed <;> assumption

/-- Corollary 4 of Cardona et al. (2009), on rooted sink-labelled DAGs. -/
theorem distance_zero (G H : Graph) (hg : Valid G) (hh : Valid H)
    (rg : Rooted G) (rh : Rooted H) : twiceSigma G H = 0 ↔ Iso G H := by
  apply SubnetworkDistance.distance_zero <;> assumption

/-- The triangle inequality for the doubled published metric. -/
theorem distance_triangle (G H J : Graph) :
    twiceSigma G J ≤ twiceSigma G H + twiceSigma H J := by
  apply SubnetworkDistance.distance_triangle <;> assumption

/-- Theorem 2. Machine cost includes both the isomorphism tests and tallying. -/
theorem distance_time : ∃ K c : ℕ, ∀ t : ℕ, 0 < t →
    ∃ M : Turing.TM2ComputableInTime (@inputBits t) Computability.encodeNat (@numerator t),
      ∀ n, M.time n ≤ (n + 2) ^ (K * (1 + Nat.log2 (2 + t)) ^ c) := by
  apply SubnetworkDistance.distance_time <;> assumption

/-- Corollary 3's reduction from the hybrid indegree bound (tree vertices have indegree ≤ 1). -/
theorem bounded_indegree_child (G : Graph) (d : ℕ)
    (h : ∀ v ∈ G.nodes, 1 < (parents G v).card → (parents G v).card ≤ d) :
    ChildCondition G (max 1 d) := by
  apply SubnetworkDistance.bounded_indegree_child <;> assumption

/-- Recovering an eligible path backwards gives a unique starting vertex. -/
theorem address_unique (G : Graph) (h : Valid G) (u v a n : ℕ)
    (hu : u ∈ G.nodes) (hv : v ∈ G.nodes)
    (p : HasAddress G u a n) (q : HasAddress G v a n) : u = v := by
  apply SubnetworkDistance.address_unique <;> assumption

/-- Theorem 4. The key sets encode the complete canonically labelled digraph. -/
theorem key_code_complete (G H : Graph) (hg : Valid G) (hh : Valid H)
    (cg : ChildCondition G 1) (ch : ChildCondition H 1) :
    keyCode G = keyCode H ↔ Iso G H := by
  apply SubnetworkDistance.key_code_complete <;> assumption

end SubnetworkDistanceChallenge
