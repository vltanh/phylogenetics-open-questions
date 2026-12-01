import GoodForest.DynamicDefs
import GoodForest.Optimization

namespace GoodForest
open SimpleGraph
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G F : SimpleGraph V} {S : Finset V}

/-- Double counting actual edge-vertex incidences, with natural weights. -/
theorem forest_cost_degree (S : Finset V) (w : V → ℕ) (F : SimpleGraph V) :
    forestCost S w F = ∑ v ∈ S, w v * F.degree v := by
  classical
  unfold forestCost markedEdgeCost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  rw [← F.incidenceFinset_eq_filter v]
  simp [Nat.mul_comm]

theorem forest_marked_degree (hF : SpanningForest G F)
    (hd : ∀ v ∈ S, G.degree v = 2) (v : V) (hv : v ∈ S) :
    F.degree v = 1 ∨ F.degree v = 2 := by
  have hp : 0 < G.degree v := by rw [hd v hv]; decide
  obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp hp
  obtain ⟨z, hz⟩ := (hF.2.2 v u hu.reachable).nonempty_neighborSet_left hu.ne
  have hpos : 0 < F.degree v := hz.degree_pos_left
  have hle : F.degree v ≤ G.degree v := SimpleGraph.degree_le_of_le hF.1
  rw [hd v hv] at hle
  omega

/-- Exact edge cost equals a constant plus the weighted internal marked set. -/
theorem binary_forest_cost (hF : SpanningForest G F)
    (hd : ∀ v ∈ S, G.degree v = 2) (w : V → ℕ) :
    forestCost S w F = (∑ v ∈ S, w v) + internalCost S w F := by
  classical
  rw [forest_cost_degree]
  unfold internalCost internal
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hl : Leaf F v ↔ F.degree v = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.symm
  rcases forest_marked_degree hF hd v hv with h | h
  · have hleaf : Leaf F v := hl.mpr h
    simp [h, hleaf]
  · have hleaf : ¬ Leaf F v := by intro hh; have := hl.mp hh; omega
    simp [h, hleaf, Nat.mul_succ]

/-- The minimizers are exactly the same actual spanning forests. -/
theorem binary_forest_minimizers (hF : SpanningForest G F)
    (hd : ∀ v ∈ S, G.degree v = 2) (w : V → ℕ) :
    (∀ T, SpanningForest G T → forestCost S w F ≤ forestCost S w T) ↔
      (∀ T, SpanningForest G T → internalCost S w F ≤ internalCost S w T) := by
  constructor <;> intro h T hT
  · have hh := h T hT
    rw [binary_forest_cost hF hd w, binary_forest_cost hT hd w] at hh
    exact Nat.le_of_add_le_add_left hh
  · rw [binary_forest_cost hF hd w, binary_forest_cost hT hd w]
    exact Nat.add_le_add_left (h T hT) _

theorem cheapest_copy_allowed (marked : Sym2 V → Prop) (F : SimpleGraph V) :
    CopyAllowed marked (cheapestCopy marked) F := by
  intro e _ he
  simp [cheapestCopy, he]

theorem cheapest_copy_cost (marked : Sym2 V → Prop) (w : Sym2 V → ℕ)
    (F : SimpleGraph V) :
    copyCost w (cheapestCopy marked) F = currentCost marked w F := by
  simp [copyCost, currentCost, cheapestCopy]

theorem copy_cost_lower_bound (marked : Sym2 V → Prop) (w : Sym2 V → ℕ)
    (q : Sym2 V → Bool) (F : SimpleGraph V) (hq : CopyAllowed marked q F) :
    currentCost marked w F ≤ copyCost w q F := by
  apply Finset.sum_le_sum
  intro e he
  by_cases hm : marked e
  · simp [hm, hq e he hm]
  · simp [hm]

/-- Forgetting copy labels gives the exact minimum-cost forest problem. -/
theorem copy_forest_minimizers (marked : Sym2 V → Prop) (w : Sym2 V → ℕ)
    (hF : SpanningForest G F) :
    (∀ T, SpanningForest G T → currentCost marked w F ≤ currentCost marked w T) ↔
      (∀ T, SpanningForest G T → ∀ q, CopyAllowed marked q T →
        copyCost w (cheapestCopy marked) F ≤ copyCost w q T) := by
  constructor
  · intro h T hT q hq
    rw [cheapest_copy_cost]
    exact (h T hT).trans (copy_cost_lower_bound marked w q T hq)
  · intro h T hT
    have hh := h T hT (cheapestCopy marked) (cheapest_copy_allowed marked T)
    simpa only [cheapest_copy_cost] using hh

/-- The actual weighted endpoint cost is precisely the activated parent cost. -/
theorem parent_edge_cost (parent : Sym2 V → V) (w : V → ℕ)
    (hf : ParentFrontier G S parent) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    markedEdgeCost S w e = if parent e ∈ S then w (parent e) else 0 := by
  unfold markedEdgeCost
  by_cases hp : parent e ∈ S
  · rw [if_pos hp]
    rw [Finset.sum_eq_single (parent e)]
    · simp [(hf e he).1]
    · intro v hv hvp
      have hn : v ∉ e := fun h => hvp ((hf e he).2 v hv h)
      simp [hn]
    · exact fun hn => False.elim (hn hp)
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro v hv
    have hn : v ∉ e := by
      intro h
      have hvp := (hf e he).2 v hv h
      exact hp (hvp ▸ hv)
    simp [hn]

theorem parent_forest_cost (parent : Sym2 V → V) (w : V → ℕ)
    (hf : ParentFrontier G S parent) (hFG : F ≤ G) :
    currentCost (fun e => parent e ∈ S) (fun e => w (parent e)) F =
      forestCost S w F := by
  unfold currentCost forestCost
  apply Finset.sum_congr rfl
  intro e he
  have hcost := (parent_edge_cost parent w hf e (SimpleGraph.edgeFinset_mono hFG he)).symm
  by_cases hmarked : parent e ∈ S <;> simpa [hmarked] using hcost

/-- The parent-copy optimization is the binary marked-leaf optimization itself. -/
theorem parent_copy_binary_minimizers (parent : Sym2 V → V) (w : V → ℕ)
    (hf : ParentFrontier G S parent) (hF : SpanningForest G F)
    (hd : ∀ v ∈ S, G.degree v = 2) :
    (∀ T, SpanningForest G T → internalCost S w F ≤ internalCost S w T) ↔
      (∀ T, SpanningForest G T → ∀ q, CopyAllowed (fun e => parent e ∈ S) q T →
        copyCost (fun e => w (parent e)) (cheapestCopy (fun e => parent e ∈ S)) F ≤
          copyCost (fun e => w (parent e)) q T) := by
  have hb :
      (∀ T, SpanningForest G T →
        currentCost (fun e => parent e ∈ S) (fun e => w (parent e)) F ≤
          currentCost (fun e => parent e ∈ S) (fun e => w (parent e)) T) ↔
      (∀ T, SpanningForest G T → forestCost S w F ≤ forestCost S w T) := by
    constructor <;> intro h T hT
    · have hh := h T hT
      simpa only [parent_forest_cost parent w hf hF.1,
        parent_forest_cost parent w hf hT.1] using hh
    · rw [parent_forest_cost parent w hf hF.1, parent_forest_cost parent w hf hT.1]
      exact h T hT
  exact (binary_forest_minimizers hF hd w).symm.trans
    (hb.symm.trans (copy_forest_minimizers (fun e => parent e ∈ S)
      (fun e => w (parent e)) hF))

/-- Growing the marked set and shrinking the live set only removes copies. -/
theorem live_copies_antitone {A A' S S' : Finset (Sym2 V)}
    (ha : A' ⊆ A) (hs : S ⊆ S') : liveCopies A' S' ⊆ liveCopies A S := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · apply Finset.mem_union_left
    obtain ⟨heA, heT⟩ := Finset.mem_product.mp he
    exact Finset.mem_product.mpr ⟨ha heA, heT⟩
  · apply Finset.mem_union_right
    obtain ⟨heA, heF⟩ := Finset.mem_product.mp he
    obtain ⟨heA, heS⟩ := Finset.mem_sdiff.mp heA
    exact Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨ha heA, fun h => heS (hs h)⟩, heF⟩

/-- Uniformly shifting edge costs changes every fixed-size forest by a constant. -/
theorem shifted_copy_cost (B : Finset (Sym2 V)) (c : Sym2 V → ℕ) :
    (∑ e ∈ B, (1 + c e)) = B.card + ∑ e ∈ B, c e := by
  simp [Finset.sum_add_distrib]

end
end GoodForest
