module
public import SparseQuest.StreamDefs
public import SparseQuest.Witness
public import SparseQuest.Resolution

@[expose] public noncomputable section

namespace SparseQuest

open Finset

theorem streamLoses {α : Type*} [DecidableEq α] (X : Finset (Split α))
    (A B : Split α) (o : Query α) (ha : A ∈ X) (hb : B ∈ X)
    (wit : Witnesses o.1 A B) :
    screenPair X A B o ⊂ X ∧
      ∀ C ∈ X, C ∉ screenPair X A B o →
        (C = A ∨ C = B) ∧ ∃ u, restrictSplit C o.1 = some u ∧ u ≠ o.2 := by
  obtain ⟨u, v, rA, rB, ne⟩ : ∃ u v, restrictSplit A o.1 = some u ∧
      restrictSplit B o.1 = some v ∧ u ≠ v := by
    unfold Witnesses at wit
    cases h : restrictSplit A o.1 <;> cases k : restrictSplit B o.1 <;>
      simp [h, k] at wit
    exact ⟨_, _, rfl, rfl, wit⟩
  constructor
  · refine ⟨filter_subset _ _, fun sub => ?_⟩
    have au := (mem_filter.mp (sub ha)).2.resolve_left (fun h => h.1 rfl)
    have bv := (mem_filter.mp (sub hb)).2.resolve_left (fun h => h.2 rfl)
    exact ne (Option.some.inj (rA.symm.trans (au.trans (bv.symm.trans rB))))
  · intro C hc miss
    have discard : ¬ ((C ≠ A ∧ C ≠ B) ∨ restrictSplit C o.1 = some o.2) :=
      fun keep => miss (mem_filter.mpr ⟨hc, keep⟩)
    have equal : C = A ∨ C = B := by
      by_contra! diff
      exact discard (Or.inl diff)
    refine ⟨equal, ?_⟩
    rcases equal with rfl | rfl
    · exact ⟨u, rA, fun eq => discard (Or.inr (rA.trans (congrArg some eq)))⟩
    · exact ⟨v, rB, fun eq => discard (Or.inr (rB.trans (congrArg some eq)))⟩

private lemma keep {α : Type*} [DecidableEq α] {X U : Finset (Split α)}
    {A B : Split α} {o : Query α} (ha : A ∈ X) (hb : B ∈ X)
    (wit : Witnesses o.1 A B) (comp : CompatibleSet U)
    (sub : U ⊆ X) (good : Displays U o) : U ⊆ screenPair X A B o := by
  obtain ⟨D, hd, rD⟩ := good
  intro C hc
  by_contra miss
  obtain ⟨u, rC, ne⟩ := ((streamLoses X A B o ha hb wit).2 C (sub hc) miss).2
  exact ne (compatible_restrictions C D o.1 u o.2 (comp C hc D hd) rC rD)

theorem streamInvariant {α : Type*} [DecidableEq α] (r : α)
    (X T Y : Finset (Split α)) (qs : List (Query α))
    (run : PairTrace r T X qs Y) (compat : CompatibleSet T) (contained : T ⊆ X) :
    T ⊆ Y ∧ Y ⊆ X ∧ qs.length + Y.card ≤ X.card ∧
    (∀ o ∈ qs, r ∈ o.1 ∧ Displays T o) ∧
    ∀ U : Finset (Split α), CompatibleSet U → U ⊆ X → (∀ o ∈ qs, Displays U o) → U ⊆ Y := by
  induction run with
  | done X =>
    exact ⟨contained, Subset.rfl, by simp, by simp, fun _ _ s _ => s⟩
  | @next X Y A B qs o ha hb _ a w good _ ih =>
    obtain ⟨survive, down, len, answers, all⟩ := ih (keep ha hb w compat contained good)
    have shrinks := (streamLoses X A B o ha hb w).1
    refine ⟨survive, Subset.trans down shrinks.1, ?_, ?_, ?_⟩
    · have := card_lt_card shrinks
      rw [List.length_cons]
      omega
    · exact List.forall_mem_cons.mpr ⟨⟨a, good⟩, answers⟩
    · intro U comp sub ok
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp ok
      exact all U comp (keep ha hb w comp sub head) tail

theorem streamExists {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X T : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) :
    ∃ qs, PairTrace r T X qs T := by
  by_cases h : CompatibleSet X
  · have eq := binaryMaximal V r T X inV enough binary contained h valid
    subst X
    exact ⟨[], .done T⟩
  unfold CompatibleSet at h
  push Not at h
  obtain ⟨A, ha, B, hb, hc⟩ := h
  obtain ⟨q, sub, card, anc, wit⟩ := anchorWitness V r A B inV (valid A ha) (valid B hb) hc
  obtain ⟨u, good⟩ := anchoredResolution V r T binary q sub card anc
  have red := (streamLoses X A B (q,u) ha hb wit).1
  have lt := card_lt_card red
  obtain ⟨qs, run⟩ := streamExists V r (screenPair X A B (q,u)) T inV enough binary
    (keep ha hb wit binary.2.1 contained good) (fun C hC => valid C (red.1 hC))
  exact ⟨(q,u) :: qs, .next ha hb hc anc wit good run⟩
termination_by X.card

private lemma winner {α : Type*} [DecidableEq α] {T U : Finset (Split α)}
    {qs : List (Query α)} (good : ∀ o ∈ qs, Displays T o)
    (bad : ¬ ∀ o ∈ qs, Displays U o) : score U qs < score T qs := by
  classical
  unfold score
  have full : (qs.filter fun o => decide (Displays T o)).length = qs.length :=
    List.length_filter_eq_length_iff.mpr (by simpa using good)
  rw [full]
  apply lt_of_le_of_ne (List.length_filter_le _ _)
  exact fun eq => bad (by simpa using List.length_filter_eq_length_iff.mp eq)

theorem streamRecovery {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X T Y : Finset (Split α)) (qs : List (Query α))
    (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A)
    (run : PairTrace r T X qs Y) (terminal : CompatibleSet Y) :
    Y = T ∧ qs.length + Y.card ≤ X.card ∧ qs.length ≤ X.card - (V.card - 3) ∧
    (qs.dedup.map Prod.fst).Nodup ∧
    ∀ U : Finset (Split α), BinarySystem V r U → U ⊆ X → U ≠ T →
      score U qs < score T qs ∧ score U qs.dedup < score T qs.dedup := by
  obtain ⟨survive, sub, len, all, ok⟩ := streamInvariant r X T Y qs run binary.2.1 contained
  have eq := binaryMaximal V r T Y inV enough binary survive terminal (fun C h => valid C (sub h))
  have good : ∀ o ∈ qs, Displays T o := fun o h => (all o h).2
  have distinct : (qs.dedup.map Prod.fst).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_dedup qs)
    intro a ha b hb same
    obtain ⟨A, hA, fa⟩ := good a (List.mem_dedup.mp ha)
    obtain ⟨B, hB, fb⟩ := good b (List.mem_dedup.mp hb)
    rw [same] at fa
    exact Prod.ext same (compatible_restrictions A B b.1 a.2 b.2 (binary.2.1 A hA B hB) fa fb)
  refine ⟨eq, len, ?_, distinct, ?_⟩
  · rw [eq, binary.2.2] at len
    omega
  intro U tree ad diff
  have bad : ¬ ∀ o ∈ qs, Displays U o := by
    intro allU
    have subU := ok U tree.2.1 ad allU
    rw [eq] at subU
    exact diff (eq_of_subset_of_card_le subU (by rw [tree.2.2, binary.2.2]))
  exact ⟨winner good bad, winner (by simpa using good) (by simpa using bad)⟩

end SparseQuest
