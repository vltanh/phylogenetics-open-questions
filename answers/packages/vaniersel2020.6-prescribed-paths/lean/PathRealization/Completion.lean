module

public import PathRealization.Compression
public import PathRealization.Core

@[expose] public section

namespace PathRealization

private def capNeighbors : Fin 5 → Finset (Fin 5) :=
  ![{1, 2}, {0, 3, 4}, {0, 3, 4}, {1, 2, 4}, {1, 2, 3}]

private def cap : SimpleGraph (Fin 5) where
  Adj i j := j ∈ capNeighbors i
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private theorem capDegree (i : Fin 5) : degree cap i = if i = 0 then 2 else 3 := by
  change (↑(capNeighbors i) : Set (Fin 5)).ncard = _
  rw [Set.ncard_coe_finset]
  revert i
  decide

private theorem capReach (i : Fin 5) : cap.Reachable 0 i := by
  fin_cases i
  · rfl
  · exact (show cap.Adj 0 1 by change 1 ∈ capNeighbors 0; decide).reachable
  · exact (show cap.Adj 0 2 by change 2 ∈ capNeighbors 0; decide).reachable
  · exact (show cap.Adj 0 1 by change 1 ∈ capNeighbors 0; decide).reachable.trans (show cap.Adj 1 3 by change 3 ∈ capNeighbors 1; decide).reachable
  · exact (show cap.Adj 0 1 by change 1 ∈ capNeighbors 0; decide).reachable.trans (show cap.Adj 1 4 by change 4 ∈ capNeighbors 1; decide).reachable

private abbrev Need {m : ℕ} (G : SimpleGraph (Fin m)) := {v // degree G v = 2}
private abbrev Completed {m : ℕ} (G : SimpleGraph (Fin m)) := Fin m ⊕ (Need G × Fin 5)

private def completed {m : ℕ} (G : SimpleGraph (Fin m)) : SimpleGraph (Completed G) where
  Adj := fun u v => match u, v with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (v, i) => u = v.val ∧ i = 0
    | .inr (u, i), .inl v => v = u.val ∧ i = 0
    | .inr (u, i), .inr (v, j) => u = v ∧ cap.Adj i j
  symm := ⟨by
    rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (v | ⟨v, i⟩) h
    · exact G.irrefl h
    · exact cap.irrefl h.2⟩

private theorem baseDegree {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) :
    degree (completed G) (Sum.inl v) = degree G v + if degree G v = 2 then 1 else 0 := by
  classical
  let V : Set (Completed G) := Sum.inl '' G.neighborSet v
  let A : Set (Completed G) := {w | ∃ h : degree G v = 2, w = Sum.inr (⟨v, h⟩, 0)}
  have hSplit : (completed G).neighborSet (Sum.inl v) = V ∪ A := by
    ext w
    rcases w with w | ⟨w, i⟩
    · simp [SimpleGraph.neighborSet, completed, V, A]
    · change v = w.val ∧ i = 0 ↔ _
      simp [V, A]
      intro _
      constructor
      · intro h
        exact ⟨h.symm ▸ w.property, Subtype.ext h.symm⟩
      · rintro ⟨_, e⟩
        exact (congrArg Subtype.val e).symm
  have hDisjoint : Disjoint V A := Set.disjoint_left.mpr (by
    rintro w ⟨u, _, rfl⟩ ⟨h, absurd⟩
    exact Sum.inl_ne_inr absurd)
  rw [degree, hSplit, Set.ncard_union_eq hDisjoint, Set.ncard_image_of_injective _ Sum.inl_injective]
  change degree G v + A.ncard = _
  congr 1
  by_cases h : degree G v = 2
  · have e : A = {Sum.inr (⟨v,h⟩, 0)} := by ext w; simp [A,h]
    rw [e, Set.ncard_singleton, ite_eq_left h]
  · have e : A = ∅ := by ext w; simp [A,h]
    rw [e, Set.ncard_empty, ite_eq_right h]

private theorem attachedDegree {m : ℕ} (G : SimpleGraph (Fin m)) (v : Need G) (i : Fin 5) :
    degree (completed G) (Sum.inr (v, i)) = 3 := by
  classical
  let f : Fin 5 → Completed G := fun j => Sum.inr (v, j)
  let V : Set (Completed G) := f '' cap.neighborSet i
  let A : Set (Completed G) := if i = 0 then {Sum.inl v.val} else ∅
  have hSplit : (completed G).neighborSet (Sum.inr (v,i)) = V ∪ A := by
    ext w
    rcases w with w | ⟨w, j⟩
    · by_cases hi : i = 0 <;> simp [SimpleGraph.neighborSet, completed, V, A, f, hi]
    · by_cases hi : i = 0 <;>
        simp [SimpleGraph.neighborSet, completed, V, A, f, hi, eq_comm (a := v) (b := w), and_comm]
  have hDisjoint : Disjoint V A := Set.disjoint_left.mpr (by
    by_cases hi : i = 0 <;> simp [A, hi, V, f])
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
  rw [degree, hSplit, Set.ncard_union_eq hDisjoint, Set.ncard_image_of_injective _ hf]
  change degree cap i + A.ncard = 3
  rw [capDegree]
  by_cases hi : i = 0 <;> simp [A, hi]

private theorem completedConnected {m : ℕ} (G : SimpleGraph (Fin m)) (h : G.Preconnected) :
    (completed G).Preconnected := by
  let f : G →g completed G := ⟨Sum.inl, fun h => h⟩
  have toBase (v : Completed G) : ∃ w : Fin m, (completed G).Reachable (Sum.inl w) v := by
    rcases v with v | ⟨v, i⟩
    · exact ⟨v, .rfl⟩
    · let g : cap →g completed G := ⟨fun j => Sum.inr (v, j), fun h => ⟨rfl, h⟩⟩
      have link : (completed G).Adj (Sum.inl v.val) (Sum.inr (v, 0)) := ⟨rfl,rfl⟩
      exact ⟨v.val, link.reachable.trans ((capReach i).map g)⟩
  intro x y
  obtain ⟨u, hu⟩ := toBase x
  obtain ⟨v, hv⟩ := toBase y
  exact hu.symm.trans (((h u v).map f).trans hv)

/-- Every admissible quotient extends to a binary network within the manuscript's vertex bound. -/
theorem bounded_of_admissible {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Admissible D) :
    ∃ m, m ≤ n + 6 * positions D ∧ ∃ H : LabeledGraph n m, Network H ∧ Fits D H := by
  classical
  obtain ⟨m, hm, H, conn, fits, leafDeg, restDeg⟩ := admissible_core_structure hn D hD
  let G := H.graph
  let inject : Fin n ⊕ Need G → Fin m := Sum.elim H.leaf Subtype.val
  have hinj : Function.Injective inject := by
    rintro (x | u) (y | v) eq
    · exact congrArg Sum.inl (H.leaf.injective eq)
    · exact (by have h : H.leaf x = v.val := eq; have := leafDeg x; rw [h, v.property] at this; omega)
    · exact (by have h : H.leaf y = u.val := eq.symm; have := leafDeg y; rw [h, u.property] at this; omega)
    · exact congrArg Sum.inr (Subtype.ext eq)
  have hcard : n + Fintype.card (Need G) ≤ m := by
    simpa using Fintype.card_le_of_injective inject hinj
  let N := Fintype.card (Completed G)
  have cardN : N = m + Fintype.card (Need G) * 5 := by simp [N]
  let e : Completed G ≃ Fin N := Fintype.equivFin _
  let incl : Fin m ↪ Fin N := (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Completed G).trans e.toEmbedding
  let result : LabeledGraph n N := ⟨(completed G).map e.toEmbedding, H.leaf.trans incl⟩
  have hadj (u v : Fin m) (h : G.Adj u v) : result.graph.Adj (incl u) (incl v) :=
    SimpleGraph.map_adj_apply.mpr (show (completed G).Adj (Sum.inl u) (Sum.inl v) from h)
  have mappedDegree (v : Completed G) : degree result.graph (e v) = degree (completed G) v := by
    change (((completed G).map e.toEmbedding).neighborSet (e.toEmbedding v)).ncard = _
    rw [SimpleGraph.neighborSet_map (completed G) e.toEmbedding]
    exact Set.ncard_image_of_injective _ e.toEmbedding.injective
  refine ⟨N, by rw [cardN]; omega, result, ⟨?_, ?_⟩, ?_⟩
  · exact ((SimpleGraph.Iso.map e (completed G)).preconnected_iff).mp (completedConnected G conn)
  · rw [ite_eq_right (by omega)]
    constructor
    · intro x
      change degree result.graph (e (Sum.inl (H.leaf x))) = 1
      rw [mappedDegree, baseDegree, leafDeg]
      decide
    · intro v hv
      let w := e.symm v
      have ev : e w = v := e.apply_symm_apply v
      rw [← ev, mappedDegree]
      rcases w with u | ⟨u,i⟩
      · have hu (x : Fin n) : H.leaf x ≠ u := fun eq =>
          hv x (by change e (Sum.inl (H.leaf x)) = v; rw [eq]; exact ev)
        rw [baseDegree]
        rcases restDeg u hu with h | h <;> rw [h] <;> decide
      · exact attachedDegree G u i
  · intro x y h
    obtain ⟨p, hp⟩ := fits x y h
    exact ⟨p.trans incl, congrArg incl hp.1, congrArg incl hp.2.1,
      fun i => hadj _ _ (hp.2.2 i)⟩

end PathRealization
