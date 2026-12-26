import RootedArcAddition.Main

namespace RootedArcAdditionChallenge

open RootedArcAddition

theorem ordered_antichain_lower_bound {base q n k : ℕ} (hn : 0 < n)
    (A : Fin q → Finset ℕ) (stage : ℕ → ℕ → ℕ → Prop)
    (hbound : ∀ i {v}, v ∈ A i → v < base)
    (hsize : ∀ i, n < (A i).card)
    (hinitial : ∀ i, Antichain (Reach (stage 0)) (A i : Set ℕ))
    (hordered : ∀ i j, i < j →
      Ordered (Reach (stage 0)) (A i : Set ℕ) (A j : Set ℕ))
    (steps : ∀ t < k, RawStep (stage t) (stage (t+1)) (base+2*t))
    (support : Support (stage k) (base+2*k) n) : q ≤ k := by
  exact RootedArcAddition.raw_sequence_support_lower_bound hn A stage
    hbound hsize hinitial hordered steps support

theorem fischer_francis_counterexample :
    LeafSurplusOne (Counterexample.graph 0) 11 0 {10} ∧
    DistanceExactly (Counterexample.graph 0) 11 0 {10} 3 := by
  exact Counterexample.fischer_francis_counterexample

theorem counterexample_is_binary :
    Counterexample.indegree 0 0 = 0 ∧ Counterexample.outdegree 0 0 = 2 ∧
    Counterexample.indegree 0 10 = 1 ∧ Counterexample.outdegree 0 10 = 0 ∧
    (∀ v : Fin 11, v.val ≠ 0 → v.val ≠ 10 →
      (Counterexample.indegree 0 v.val = 1 ∧ Counterexample.outdegree 0 v.val = 2) ∨
      (Counterexample.indegree 0 v.val = 2 ∧ Counterexample.outdegree 0 v.val = 1)) ∧
    (∀ v < 11, Reach (Counterexample.graph 0) 0 v) ∧
    (∀ v, ¬Counterexample.graph 0 v v) ∧
    (∀ u v, Reach (Counterexample.graph 0) u v →
      Reach (Counterexample.graph 0) v u → u = v) := by
  rcases Counterexample.binary_degrees with ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact ⟨h₁, h₂, h₃, h₄, h₅, Counterexample.base_root_reaches,
    Counterexample.graph_loopless 0 (by decide),
    fun _ _ h h' => Counterexample.graph_acyclic 0 (by decide) h h'⟩

end RootedArcAdditionChallenge
