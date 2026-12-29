module

public import TripletPareto.Unique

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat} {H : Family (Label r)}

/-- `lem:common` A nonempty collection of optima has the same proper clusters in its strict consensus. -/
theorem shared_shape (h : 2 ≤ r) (i : Fin r) (P : Family (Label r) → Prop)
    (one : ∃ K, P K) (all : ∀ K, P K → Maximizes i K) :
    SameShape (fun C => ∀ K, P K → K C) (grown r witness) := by
  intro C pr
  obtain ⟨A,a⟩ := one
  exact ⟨fun hc => (unique_shape h i (all A a) C pr).mp (hc A a),
    fun w K k => (unique_shape h i (all K k) C pr).mpr w⟩

theorem forced_reversal (h : 2 ≤ r) (i : Fin r) (m : Maximizes i H) : opposes H ∧ ¬keeps H := by
  apply robust_reversal m.1 i
  rw [maximal_value i m]
  omega

theorem consensus_laminar (i : Fin r) : Laminar (strictConsensus i) := by
  intro C D c d
  exact (witness_maximizes i).1 (c _ (witness_maximizes i)) (d _ (witness_maximizes i))

/-- `thm:star` The strict consensus displays the unsupported incompatible triplet. -/
theorem star_reversal (h : 2 ≤ r) (i : Fin r) :
    opposes (strictConsensus i) ∧ ¬keeps (strictConsensus i) ∧
    SameShape (strictConsensus i) (grown r witness) := by
  have common : strictConsensus i (front r) :=
    fun _ m => force_front (optimal_pinned h i m) i
  have o : opposes (strictConsensus i) :=
    ⟨front r,common,.inl rfl,.inr (.inl rfl),by simp [front]⟩
  exact ⟨o,incompatible (consensus_laminar i) o,
    shared_shape h i (Maximizes i) ⟨_,witness_maximizes i⟩ (fun _ m => m)⟩

/-- `thm:family` Unanimous binary input trees force the contrary resolution in every maximum and in strict consensus. -/
theorem family_counterexample (h : 2 ≤ r) (i : Fin r) :
    (growProfile r).Nodup ∧
    (∀ K ∈ growProfile r, Binary K ∧ keeps K ∧ ¬opposes K) ∧
    Binary (grown r witness) ∧ Maximizes i (grown r witness) ∧
    actualScore i (grown r witness) = optimumValue r ∧
    (∀ K, Maximizes i K → SameShape K (grown r witness) ∧ opposes K ∧ ¬keeps K) ∧
    opposes (strictConsensus i) ∧ ¬keeps (strictConsensus i) ∧
    SameShape (strictConsensus i) (grown r witness) :=
  ⟨profile_distinct i,input_properties i,grown_binary witness_example r,witness_maximizes i,
    witness_attains i,fun _ m => ⟨unique_shape h i m,forced_reversal h i m⟩,star_reversal h i⟩

/-- `cor:seven` The seven-label instance has optimum seventy-one and exclusion ceiling seventy. -/
theorem seven_scores (i : Fin 2) :
    actualScore i (grown 2 witness) = 71 ∧
    actualScore i (grown 2 inputA) = 70 ∧
    (∀ K, Laminar K → ¬opposes K → actualScore i K ≤ 70) ∧
    opposes (strictConsensus i) := by
  have a : optimumValue 2 = 71 := by decide +kernel
  have b : ceilingWithout 2 = 70 := by decide +kernel
  refine ⟨(witness_attains i).trans a,(first_attains i).1.trans b,
    fun _ l n => ?_,(star_reversal (by decide) i).1⟩
  exact b ▸ exclusion_bound l n i

end
end TripletPareto
