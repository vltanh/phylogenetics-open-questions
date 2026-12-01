import ProfileDP.Game
import ProfileDP.Semantics
import ProfileDP.Program

/-! Self-contained public theorem headers for the paper and Palomar targets. -/
namespace ProfileDP
noncomputable section

open scoped Classical

theorem cert_game {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J))) :
    scoreGame (Q := Q) E F = directedParsimony (Q := Q) E F := by
  exact parsimony_game E F

theorem cert_distance {X I J Q : Type*} [Fintype X] [Fintype I] [Fintype J]
    [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J))) :
    parsimonyDistance (Q := Q) E F =
      max (scoreGame (Q := Q) E F) (scoreGame (Q := Q) F E) := by
  exact parsimony_orientations E F

theorem cert_sensitivity {V Q : Type*} [DecidableEq V] [DecidableEq Q]
    (E : Finset (V × V)) (B : Finset V) (c d : V → Q)
    (hoff : ∀ v, v ∉ B → c v = d v) :
    cutScore E c ≤ cutScore E d + boundaryBudget E B := by
  exact cut_sensitivity E B c d hoff

theorem cert_budget {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (B : Finset V) (D : ℤ)
    (hdegree : ∀ v ∈ B, incidentDegree E v ≤ D) :
    boundaryBudget E B ≤ D * B.card := by
  exact boundary_budget_bound E B D hdegree

theorem cert_graph_bound {V Q Z : Type*} [Fintype V] [DecidableEq V]
    [Fintype Q] [Nonempty Q] [DecidableEq Q] [Fintype Z] [Nonempty Z]
    (E : Finset (V × V)) (B : Finset V) (inside : Z → V → Q)
    (offset D : ℤ) (hdegree : ∀ v ∈ B, incidentDegree E v ≤ D) :
    ∀ b, 0 ≤ normalized (graphResponse E B inside offset) b ∧
      normalized (graphResponse E B inside offset) b ≤ D * B.card := by
  exact graph_normalized_bound E B inside offset D hdegree

theorem cert_compression {A : Type*} [Fintype A] [Nonempty A] (S : Family A) :
    Equivalent (compress S) S := by
  exact compress_equivalent S

theorem cert_cardinality {A : Type*} [Fintype A] [Nonempty A]
    (S : Family A) (D : ℕ)
    (hD : ∀ f ∈ S, ∀ a, normalized f a ≤ (D : ℤ)) :
    (compress S).card ≤ (D + 1) ^ Fintype.card A := by
  exact compressed_card_bound S D hD

theorem cert_join {O O' I I' A : Type*} [Fintype O] [Fintype O']
    [Fintype I] [Nonempty I] [Fintype I'] [Nonempty I']
    (cost : O → I → A → ℤ) (cost' : O' → I' → A → ℤ) :
    responseFamily (fun (oo : O × O') (ii : I × I') a => cost oo.1 ii.1 a + cost' oo.2 ii.2 a) =
      sumFamily (responseFamily cost) (responseFamily cost') := by
  exact response_join cost cost'

theorem cert_min_forget {O I C A : Type*} [Fintype O]
    [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    (cost : O → I → C × A → ℤ) :
    responseFamily (fun o (ci : C × I) a => cost o ci.2 (ci.1, a)) =
      mapFamily (fun f => fun a => low (fun c : C => f (c, a))) (responseFamily cost) := by
  exact response_forget_min cost

theorem cert_max_forget {O I C A : Type*} [Fintype O]
    [Fintype I] [Nonempty I] [Fintype C]
    (cost : C → O → I → A → ℤ) :
    responseFamily (fun (co : C × O) i a => cost co.1 co.2 i a) =
      unionFamily (fun c => responseFamily (cost c)) := by
  exact response_forget_max cost

theorem cert_edge {O I A : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) (δ : A → ℤ) :
    responseFamily (fun o i a => cost o i a + δ a) =
      mapFamily (fun f => fun a => f a + δ a) (responseFamily cost) := by
  exact response_shift cost δ

theorem cert_reindex {O I A B : Type*} [Fintype O] [Fintype I] [Nonempty I]
    (cost : O → I → A → ℤ) (ρ : B → A) :
    responseFamily (fun o i b => cost o i (ρ b)) =
      mapFamily (fun f => fun b => f (ρ b)) (responseFamily cost) := by
  exact response_reindex cost ρ

theorem cert_evaluator {q s r : ℕ} [NeZero q] (p : Program q s r) :
    TableEquivalent (evaluate p) (exhaustive p) := by
  exact evaluate_correct p

theorem cert_optimum {q s r : ℕ} [NeZero q] (p : Program q s r)
    (b : Colors q s) (v : ℤ) :
    Optimal (evaluate p b) v ↔ Optimal (exhaustive p b) v := by
  exact program_optimum p b v

theorem cert_attainability {q s r : ℕ} [NeZero q] (p : Program q s r) :
    ∀ b, evaluate p b ⊆ exhaustive p b := by
  exact evaluate_subset p

theorem cert_root_value {O I : Type*} [Fintype O] [Nonempty O]
    [Fintype I] [Nonempty I] (cost : O → I → ℤ) (v : ℤ) :
    Optimal (responseFamily (fun o i (_ : PUnit) => cost o i)) v ↔
      high (fun o => low (cost o)) = v := by
  exact root_response_optimum cost v

theorem cert_records {q s r : ℕ} [NeZero q] (T : Table q s r)
    (hbound : ∀ b, ∀ f ∈ T b, ∀ a, normalized f a ≤ (3 * r : ℕ)) :
    (∑ b : Colors q s, (compress (T b)).card) ≤
      q ^ s * (3 * r + 1) ^ (q ^ r) := by
  exact table_record_bound T hbound

theorem cert_parameters (k t K : ℕ) (hkt : k ≤ t) (htK : t ≤ K)
    (happrox : K ≤ 3 * t) (hstruct : t ≤ 1120 * k) :
    2 * k ≤ 2 * K ∧ 2 * K ≤ 6720 * k := by
  exact parameter_bridge k t K hkt htK happrox hstruct

/-- The explicit compiler interface identifies all exhaustive response functions
with literal graph costs. It assumes no numerical distance or optimality fact. -/
theorem cert_graph_program {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    {q : ℕ} [NeZero q]
    (E : Finset ((X ⊕ I) × (X ⊕ I))) (F : Finset ((X ⊕ J) × (X ⊕ J)))
    (p : Program q 0 0) (v : ℤ)
    (hrepresentation : exhaustive p Fin.elim0 =
      responseFamily (fun (cb : (X → Fin q) × (J → Fin q)) (a : I → Fin q)
        (_ : Colors q 0) =>
          cutScore E (Sum.elim cb.1 a) - cutScore F (Sum.elim cb.1 cb.2))) :
    Optimal (evaluate p Fin.elim0) v ↔ directedParsimony (Q := Fin q) E F = v := by
  rw [program_optimum, hrepresentation, constant_response_optimum]
  change scoreGame (Q := Fin q) E F = v ↔ directedParsimony (Q := Fin q) E F = v
  rw [parsimony_game]

end
end ProfileDP
