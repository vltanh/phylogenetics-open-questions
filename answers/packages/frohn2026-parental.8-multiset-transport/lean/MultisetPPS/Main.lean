module

public import MultisetPPS.Defs

set_option autoImplicit false

@[expose] public section

namespace MultisetPPS

private theorem strictReach_of_mem (N : Network) {u v : ℕ} {p : Path}
    (hf : follows N u p) (hm : v ∈ p) : Relation.TransGen (arcRel N) u v := by
  induction p generalizing u with
  | nil => simp at hm
  | cons head rest ih =>
    rcases List.mem_cons.mp hm with rfl | hr
    · exact Relation.TransGen.single hf.1
    · exact (Relation.TransGen.single hf.1).trans (ih hf.2 hr)

/-- An occurrence in an acyclic network visits each original vertex at most once. -/
theorem path_nodup (N : Network) (hN : RootedDAG N) (p : Path)
    (hp : follows N N.root p) : (N.root :: p).Nodup := by
  have hn : ∀ (u : ℕ) (ps : Path), follows N u ps → (u :: ps).Nodup := by
    intro u ps
    induction ps generalizing u with
    | nil => simp
    | cons head rest ih =>
      intro hf
      apply List.nodup_cons.mpr
      exact ⟨fun hm => hN.2.2.2 u (strictReach_of_mem N hf hm), ih head hf.2⟩
  exact hn N.root p hp

private theorem endpoint_take (N : Network) (p : Path) (i : Fin (p.length + 1)) :
    lastVertex N (p.take i.val) =
      (N.root :: p)[i.val]'(by simpa using i.isLt) := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => rfl
  | succ i =>
    change (p.take (i + 1)).getLast?.getD N.root = p[i]
    rw [List.take_succ_eq_append_getElem (show i < p.length by omega)]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]

private theorem prefixesAt_le_one (N : Network) (hN : RootedDAG N) (v : ℕ) (p : Path)
    (hp : follows N N.root p) : (prefixesAt N v p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, xv⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, yv⟩ := Finset.mem_filter.mp hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  rw [endpoint_take] at xv yv
  have eq := xv.trans yv.symm
  have hij := (List.Nodup.getElem_inj_iff (path_nodup N hN p hp)).mp eq
  simp [hij]

/-- The prefixes of designated witness paths give at most one copy per witness at a vertex. -/
theorem witness_bound (N : Network) (hN : RootedDAG N) (witnesses : Finset Path) (v : ℕ)
    (hw : ∀ p ∈ witnesses, follows N N.root p) :
    (witnesses.biUnion (prefixesAt N v)).card ≤ witnesses.card := by
  calc
    _ ≤ ∑ p ∈ witnesses, (prefixesAt N v p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ witnesses, 1 := Finset.sum_le_sum fun p hp => prefixesAt_le_one N hN v p (hw p hp)
    _ = witnesses.card := by simp

/-- A capacity row is exactly the condition for assigning distinct parental copies on one arc. -/
theorem row_capacity_iff {σ : Type} [Fintype σ] (requests : σ → ℕ) (supply : ℕ) :
    Nonempty ((Σ b : σ, Fin (requests b)) ↪ Fin supply) ↔ (∑ b, requests b) ≤ supply := by
  constructor
  · rintro ⟨f⟩
    simpa using Fintype.card_le_of_embedding f
  · intro h
    have hc : Fintype.card (Σ b : σ, Fin (requests b)) ≤ supply := by simpa using h
    exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)⟩

/-- The transport row allows a distinct assignment for each requested child copy. -/
theorem transport_row (P : Problem) (F : Transport) (hF : Legal P F)
    (e : ℕ × ℕ) (he : e ∈ P.network.arcs) (a : ℕ) (ha : a ∈ P.states) :
    Nonempty ((Σ b : P.states, Fin (F.flows e a b.val)) ↪ Fin (F.multiplicity e.1 a)) := by
  apply (row_capacity_iff _ _).mpr
  change (∑ b ∈ P.states.attach, F.flows e a b.val) ≤ F.multiplicity e.1 a
  rw [Finset.sum_attach]
  exact hF.2.2.2.2.1 e he a ha

namespace OpenGoals

def ExactTransport : Prop :=
  ∀ (P : Problem) (_ : Valid P) (c : ℚ),
    (∃ T, Realizes P T ∧ RealizationCost P T ≤ c) ↔
      (∃ F, Legal P F ∧ TransportCost P F ≤ c)

def HammingDistinct : Prop :=
  ∀ (P : Problem) (_ : Valid P)
    (_ : ∀ v ∈ P.network.vertices, ∀ s ∈ P.states, P.required v s ≤ 1)
    (_ : ∀ e ∈ P.network.arcs, ∀ a ∈ P.states, ∀ b ∈ P.states,
      P.cost e a b = if a = b then 0 else 1)
    (T : Realization) (_ : Realizes P T),
    ∃ U, Realizes P U ∧ Distinct P U ∧ RealizationCost P U ≤ RealizationCost P T

def UniformStarExample : Prop :=
    Minimum starProblem false 4 ∧ Minimum starProblem true 5

def WeightedDiamondExample : Prop :=
  ∀ (heavy : ℚ) (_ : 1 < heavy),
    Minimum (weightedProblem heavy) false 1 ∧ Minimum (weightedProblem heavy) true heavy

end OpenGoals

end MultisetPPS
