import GusfieldNamedPaths.Defs

open GusfieldNamedPaths

namespace GusfieldNamedPathsChallenge

theorem exchange_forces_shared_endpoint {E : Type} [DecidableEq E]
    (t : EdgeTree E) (a b : E) (v u w : Fin t.vertexCount) (S : Finset E)
    (diff : a ≠ b) (au : Touches t a v u) (bw : Touches t b v w)
    (nonempty : S.Nonempty) (ha : a ∉ S) (hb : b ∉ S)
    (path_a : IsPathSet t (insert a S)) (path_b : IsPathSet t (insert b S)) :
    ∃ z, Between t v z S ∧ Between t u z (insert a S) ∧ Between t w z (insert b S) := by
  sorry

theorem returns_named_uncontracted_path {n m : ℕ} (t : EdgeTree (Row n m))
    (o : Observation n m) (i j : Fin t.vertexCount)
    (ai : Incident t (marker o.left false) i) (bi : Incident t (marker o.left true) i)
    (aj : Incident t (marker o.right false) j) (bj : Incident t (marker o.right true) j)
    (aa : IsPathSet t (augmented o false false))
    (ba : IsPathSet t (augmented o true false))
    (ab : IsPathSet t (augmented o false true)) :
    Between t i j (o.events.map originalRow) := by
  sorry

theorem attach_markers {n m : ℕ} (data : List (Observation n m)) (t : EdgeTree (Fin m))
    (locate : Fin n → Fin t.vertexCount) (ok : NamedWitness data t locate) :
    ∃ t' : EdgeTree (Row n m), GraphWitness data t' := by
  sorry

theorem contract_markers {n m : ℕ} (data : List (Observation n m))
    (t : EdgeTree (Row n m)) (ok : GraphWitness data t) :
    ∃ (t' : EdgeTree (Fin m)) (q : Fin t.vertexCount → Fin t'.vertexCount)
        (locate : Fin n → Fin t'.vertexCount),
      Function.Surjective q ∧
      (∀ i arm u v, Touches t (marker i arm) u v → q u = q v) ∧
      (∀ e : Fin m, ∀ u v, Touches t (originalRow e) u v → Touches t' e (q u) (q v)) ∧
      (∀ i v, Incident t (marker i false) v → Incident t (marker i true) v → locate i = q v) ∧
      NamedWitness data t' locate := by
  sorry

theorem encoding_iff {n m : ℕ} (data : List (Observation n m)) :
    (∃ t locate, NamedWitness data t locate) ↔
      ∃ t, GraphWitness data t := by
  sorry

theorem sparse_size {n m : ℕ} (data : List (Observation n m)) :
    (encode data).length = n + 3 * data.length ∧
    ((encode data).map Finset.card).sum =
      2 * n + 3 * (data.map fun o => o.events.card).sum + 6 * data.length := by
  sorry

theorem path_is_root_symmetric_difference {m : ℕ} (t : EdgeTree (Fin m))
    (root u v : Fin t.vertexCount) (S : Finset (Fin m)) (ok : Between t u v S) :
    ∀ e, e ∈ S ↔ characterAt t root u e ≠ characterAt t root v e := by
  sorry

end GusfieldNamedPathsChallenge
