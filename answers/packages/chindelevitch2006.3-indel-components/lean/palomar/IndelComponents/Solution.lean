import IndelComponents.Challenge

namespace IndelComponentsSolution
open IndelComponents
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem trim_alignment (E : Finset (V × V)) (W : Weights V) (r : V)
    (hTree : rooted E r) (D P : Block V) (hP : feasible (weakColumn E) D P) :
    ∃ P', feasible (trimmedColumn E) D P' ∧ cost E W P' ≤ cost E W P := by
  sorry

theorem hull_constraints (E : Finset (V × V)) (r : V) (hTree : rooted E r)
    (data c : Column V) :
    trimmedColumn E data c ↔
      (∀ u, fixedBit E data u (c u)) ∧
        ∀ e ∈ E, monotoneEdge E data e (c e.1) (c e.2) := by
  sorry

theorem edge_category (E : Finset (V × V)) (r : V) (hTree : rooted E r)
    (data : Column V) (e : V × V) (he : e ∈ E) (s t : Bool) :
    allowedPair E data e s t ↔
      ∃ c, trimmedColumn E data c ∧ c e.1 = s ∧ c e.2 = t := by
  sorry

theorem cut_identity (E : Finset (V × V)) (W : Weights V) (P Q : Block V) :
    cost E W (P ++ Q) = cost E W P + cost E W Q - discount E W P Q := by
  sorry

theorem separability_and_budget (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (hA : A.Nonempty) (hB : B.Nonempty) :
    ((∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = cost E W P + cost E W Q) ↔
      budget E W A B = 0) ∧
    ((∃ f g : Block V → ℝ, ∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = f P + g Q) ↔
      ∀ P ∈ A, ∀ P' ∈ A, ∀ Q ∈ B, ∀ Q' ∈ B,
        discount E W P Q + discount E W P' Q' =
          discount E W P Q' + discount E W P' Q) ∧
    ((live E W A B).card = 0 →
      ∃ f g : Block V → ℝ, ∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = f P + g Q) ∧
    ∀ P₀ Q₀, minimizes A (cost E W) P₀ → minimizes B (cost E W) Q₀ →
      (∀ P ∈ A, ∀ Q ∈ B, cost E W P₀ + cost E W Q₀ - budget E W A B ≤
          cost E W (P ++ Q)) ∧
        cost E W (P₀ ++ Q₀) ≤ cost E W P₀ + cost E W Q₀ := by
  sorry

theorem frontier_dominance (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (P P' : Block V) (hp : P ∈ A) (hp' : P' ∈ A)
    (key : ∀ j ∈ live E W A B, leftFlag j P = leftFlag j P')
    (hScore : corrected E W B P' ≤ corrected E W B P) :
    ∀ Q ∈ B, cost E W (P' ++ Q) ≤ cost E W (P ++ Q) := by
  sorry

theorem frontier_size (E : Finset (V × V)) (W : Weights V)
    (A B : Set (Block V)) (pool : Finset (Block V))
    (hPool : ∀ P ∈ pool, P ∈ A) :
    ∃ kept : Finset (Block V), kept ⊆ pool ∧ kept.card ≤ 2 ^ (live E W A B).card ∧
      ∀ P ∈ pool, ∃ P' ∈ kept,
        (∀ j ∈ live E W A B, leftFlag j P = leftFlag j P') ∧
        corrected E W B P' ≤ corrected E W B P ∧
        ∀ Q ∈ B, cost E W (P' ++ Q) ≤ cost E W (P ++ Q) := by
  sorry

theorem edge_transition (E : Finset (V × V)) (W : Weights V)
    (B : Set (Block V)) (P : Block V) (c : Column V) :
    corrected E W B (P ++ [c]) = cost E W P + transitionCharge E W B P c := by
  sorry

theorem split_edge (E : Finset (V × V)) (W : Weights V) (r : V)
    (hTree : rooted E r)
    (binary : ∀ v, (E.filter (fun e => e.1 = v)).card = 0 ∨
      (E.filter (fun e => e.1 = v)).card = 2)
    (e : V × V) (he : e ∈ E) (hRoot : e.1 ≠ r)
    (hChild : ¬ leaf E e.2) :
    let A := {P | feasible (trimmedColumn E) [sideInput E e true] P}
    let B := {Q | feasible (trimmedColumn E) [sideInput E e false] Q}
    budget E W A B = 0 ∧
      (∀ P ∈ A, ∀ Q ∈ B, cost E W (P ++ Q) = cost E W P + cost E W Q) ∧
      (∀ side, ∃ c, weakColumn E (sideInput E e side) c ∧
        flagsAnchor e c = false) := by
  sorry

theorem binary_obstruction (B : ℕ) (hB : 2 ≤ B) :
    let E := fixtureEdges
    let A := {P | feasible (weakColumn E) fixtureLeft P}
    let Z := {Q | feasible (weakColumn E) fixtureRight Q}
    let AC := {P | feasible (trimmedColumn E) fixtureLeft P}
    let ZC := {Q | feasible (trimmedColumn E) fixtureRight Q}
    let joint := {R | feasible (weakColumn E) (fixtureLeft ++ fixtureRight) R}
    let unit := unitWeights (Fin 7)
    let weighted := fixtureWeights B
    (live E unit A Z).card = 0 ∧
    minimumIs A (cost E unit) 2 ∧ minimumIs Z (cost E unit) 3 ∧
    minimumIs joint (cost E unit) 4 ∧
    (∀ P Q, minimizes A (cost E unit) P → minimizes Z (cost E unit) Q →
      cost E unit (P ++ Q) = 5) ∧
    budget E weighted AC ZC = (B : ℝ) + 1 ∧
    minimumIs joint (cost E weighted) ((B : ℝ) + 3) ∧
    minimumIs AC (cost E weighted) ((B : ℝ) + 1) ∧
    minimumIs ZC (cost E weighted) ((B : ℝ) + 2) ∧
    ∀ P Q, minimizes AC (cost E weighted) P → minimizes ZC (cost E weighted) Q →
      cost E weighted (P ++ Q) = 2 * (B : ℝ) + 3 := by
  sorry

theorem compress_run (E : Finset (V × V)) (W : Weights V)
    (rule : Column V → Column V → Prop) (data : Column V)
    (P R Q : Block V) (hR : R ≠ []) (hData : ∀ c ∈ R, rule data c) :
    ∃ c ∈ R, feasible rule (List.replicate R.length data) (List.replicate R.length c) ∧
      cost E W (P ++ List.replicate R.length c ++ Q) ≤ cost E W (P ++ R ++ Q) ∧
      (∀ j, leftFlag j (P ++ List.replicate R.length c) = leftFlag j (P ++ [c])) ∧
      cost E W (P ++ List.replicate R.length c ++ Q) =
        cost E W (P ++ [c] ++ Q) + (↑(R.length - 1) : ℝ) *
          ∑ j ∈ coordinates E, W.slope j * indicator (mismatch j c) := by
  sorry

end IndelComponentsSolution
