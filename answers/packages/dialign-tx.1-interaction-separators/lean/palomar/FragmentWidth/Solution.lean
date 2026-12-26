import FragmentWidth.Main

namespace FragmentWidthChallenge

open FragmentWidth

set_option autoImplicit false

theorem encodingExact {n : ℕ} (F : Library n) (valid : F.valid) (chosen : Finset (Fin n)) :
    F.consistent chosen ↔
      ∃ s : State n, F.accepts s ∧ (∀ f, s.chosen f = true ↔ f ∈ chosen) := by
  exact FragmentWidth.encodingExact F valid chosen

theorem glueOrders {n : ℕ} (U V : Finset (Vertex n)) (s t : State n) :
    agrees (U ∩ V) s t ↔ ∃ merged : State n, agrees U s merged ∧ agrees V t merged := by
  exact FragmentWidth.glueOrders U V s t

theorem decompositionExact {n : ℕ} (F : Library n) (T : Decomposition n)
    (valid : T.valid F) (constraintHome : Constraint n → ℕ) (flagHome : Fin n → ℕ)
    (scopeHome : ∀ c ∈ F.constraints,
      constraintHome c < T.nodeCount ∧ c.scope ⊆ T.bag (constraintHome c))
    (bitHome : ∀ f, flagHome f < T.nodeCount ∧ .flag f ∈ T.bag (flagHome f))
    (value : ℝ) :
    (∃ s : State n, F.accepts s ∧
      value = ∑ f : Fin n, if s.chosen f then (F.fragments f).weight else 0) ↔
    (∃ states : ℕ → State n,
      (∀ i < T.nodeCount, 0 < i →
        agrees (T.bag i ∩ T.bag (T.parent i)) (states i) (states (T.parent i))) ∧
      (∀ c ∈ F.constraints, c.holds (states (constraintHome c))) ∧
      value = ∑ f : Fin n,
        if (states (flagHome f)).chosen f then (F.fragments f).weight else 0) := by
  exact FragmentWidth.decompositionExact F T valid constraintHome flagHome scopeHome bitHome value

theorem bandCertificate {n : ℕ} (F : Library n) (valid : F.valid)
    (shifts : ℕ → ℤ) (d J : ℕ) (width : banded F shifts d)
    (concurrency : ∀ t, ((bandBag F shifts d t).filter (fun v => v.isFlag = true)).card ≤ J) :
    (∀ v ∈ F.vertices, ∃ t ∈ bandEndpoints F shifts d, v ∈ bandBag F shifts d t) ∧
    (∀ c ∈ F.constraints, ∃ t ∈ bandEndpoints F shifts d,
      c.scope ⊆ bandBag F shifts d t) ∧
    (∀ v : Vertex n, ∀ a b c : ℤ, a ≤ b → b ≤ c →
      v ∈ bandBag F shifts d a → v ∈ bandBag F shifts d c → v ∈ bandBag F shifts d b) ∧
    (∀ t, (bandBag F shifts d t).card ≤ (F.active.image Prod.fst).card * (d + 2) + J) := by
  exact FragmentWidth.bandCertificate F valid shifts d J width concurrency

theorem greedyWitness :
    witness.valid ∧
    (∀ chosen : Finset (Fin 5), chosen.card ≤ 2 → witness.consistent chosen) ∧
    witness.score (greedy witness [0, 1, 2, 3, 4]) = 7 ∧
    IsGreatest {v : ℝ | ∃ chosen : Finset (Fin 5),
      witness.consistent chosen ∧ v = witness.score chosen} 8 := by
  exact FragmentWidth.greedyWitness

end FragmentWidthChallenge
