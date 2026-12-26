module
public import SparseQuest.Resolution
public import SparseQuest.Witness

@[expose] public noncomputable section
namespace SparseQuest
open Finset

variable {α : Type*} [DecidableEq α]

private lemma preserve {S X : Finset (Split α)} {o : Query α}
    (comp : CompatibleSet S) (sub : S ⊆ X) (good : Displays S o) :
    S ⊆ update X o := by
  obtain ⟨B, hb, ub⟩ := good
  intro A ha
  refine mem_filter.mpr ⟨sub ha, ?_⟩
  cases e : restrictSplit A o.1 with
  | none => exact Or.inl rfl
  | some u => exact Or.inr (congrArg some (compatible_restrictions A B o.1 u o.2
      (comp A ha B hb) e ub))

private lemma excluded {X : Finset (Split α)} {o : Query α}
    {A B : Split α} (ha : A ∈ update X o) (hb : B ∈ update X o) :
    ¬ Witnesses o.1 A B := by
  unfold Witnesses
  rcases (mem_filter.mp ha).2 with ha | ha <;>
    rcases (mem_filter.mp hb).2 with hb | hb <;> simp [ha, hb]

private lemma shrinks {X : Finset (Split α)} {o : Query α}
    (w : ∃ A ∈ X, ∃ B ∈ X, Conflict A B ∧ Witnesses o.1 A B) :
    (update X o).card < X.card := by
  obtain ⟨A, ha, B, hb, _, hw⟩ := w
  exact card_lt_card ⟨filter_subset _ _, fun h => excluded (h ha) (h hb) hw⟩

private lemma exists_run {V : Finset α} {r : α} {T : Finset (Split α)}
    (inV : r ∈ V) (enough : 4 ≤ V.card) (binary : BinarySystem V r T)
    (X : Finset (Split α)) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) :
    ∃ qs : List (Query α), Trace r T X qs T := by
  by_cases comp : CompatibleSet X
  · have eq := binaryMaximal V r T X inV enough binary contained comp valid
    subst X
    exact ⟨[], .done _⟩
  unfold CompatibleSet at comp
  push Not at comp
  obtain ⟨A, ha, B, hb, c⟩ := comp
  obtain ⟨q, sub, four, anchor, wit⟩ := anchorWitness V r A B inV (valid A ha) (valid B hb) c
  obtain ⟨u, hu⟩ := anchoredResolution V r T binary q sub four anchor
  have w : ∃ A ∈ X, ∃ B ∈ X, Conflict A B ∧ Witnesses (q, u).1 A B :=
    ⟨A, ha, B, hb, c, wit⟩
  have lt : (update X (q, u)).card < X.card := shrinks w
  obtain ⟨qs, run⟩ := exists_run inV enough binary (update X (q, u))
    (preserve binary.2.1 contained hu) (fun D hd => valid D (mem_filter.mp hd).1)
  exact ⟨(q, u) :: qs, .next anchor w hu run⟩
termination_by X.card

private lemma properties {r : α} {T X Y : Finset (Split α)} {qs : List (Query α)}
    (run : Trace r T X qs Y) :
    Y ⊆ X ∧ qs.length + Y.card ≤ X.card ∧ (qs.map Prod.fst).Nodup ∧
    (∀ q ∈ qs.map Prod.fst, ∃ A ∈ X, ∃ B ∈ X, Witnesses q A B) ∧
    (∀ o ∈ qs, Displays T o) ∧
    ∀ U : Finset (Split α), CompatibleSet U → U ⊆ X → (∀ o ∈ qs, Displays U o) → U ⊆ Y := by
  induction run with
  | done X =>
    exact ⟨Subset.rfl, by simp, by simp, by simp, by simp, fun _ _ h _ => h⟩
  | @next X Y qs o a w good rest ih =>
    obtain ⟨sub, len, nd, later, valid, keep⟩ := ih
    have down : update X o ⊆ X := filter_subset _ _
    refine ⟨Subset.trans sub down, ?_, ?_, ?_, ?_, ?_⟩
    · have lt : (update X o).card < X.card := shrinks w
      rw [List.length_cons]
      omega
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nd⟩
      obtain ⟨A, ha, B, hb, hw⟩ := later _ hm
      exact excluded ha hb hw
    · intro q hq
      rw [List.map_cons, List.mem_cons] at hq
      rcases hq with hq | hq
      · obtain ⟨A, ha, B, hb, _, hw⟩ := w
        exact ⟨A, ha, B, hb, hq.symm ▸ hw⟩
      · obtain ⟨A, ha, B, hb, hw⟩ := later _ hq
        exact ⟨A, down ha, B, down hb, hw⟩
    · simpa only [List.forall_mem_cons] using And.intro good valid
    · intro U comp su obs
      rw [List.forall_mem_cons] at obs
      exact keep U comp (preserve comp su obs.1) obs.2

private lemma fit (T : Finset (Split α)) (qs : List (Query α)) :
    score T qs ≤ qs.length ∧ (qs.length ≤ score T qs ↔ ∀ o ∈ qs, Displays T o) := by
  classical
  unfold score
  have h := List.length_filter_le (fun o => decide (Displays T o)) qs
  refine ⟨h, ?_⟩
  constructor
  · intro h'
    simpa using List.length_filter_eq_length_iff.mp (le_antisymm h h')
  · intro hall
    exact le_of_eq (List.length_filter_eq_length_iff.mpr (by simpa using hall)).symm

theorem exactAdaptive {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) :
    (∃ qs : List (Query α), Trace r T X qs T) ∧
    ∀ (qs : List (Query α)) (Y : Finset (Split α)),
      Trace r T X qs Y → CompatibleSet Y →
        Y = T ∧ qs.length ≤ X.card - (V.card - 3) ∧ (qs.map Prod.fst).Nodup ∧
        ∀ U : Finset (Split α), BinarySystem V r U → U ⊆ X → U ≠ T →
          score U qs < score T qs := by
  refine ⟨exists_run inV enough binary X contained valid, ?_⟩
  intro qs Y run comp
  obtain ⟨down, len, nd, _, good, keep⟩ := properties run
  have eq := binaryMaximal V r T Y inV enough binary (keep T binary.2.1 contained good)
    comp (fun A ha => valid A (down ha))
  subst Y
  refine ⟨rfl, ?_, nd, ?_⟩
  · rw [binary.2.2] at len
    omega
  intro U bu su diff
  by_contra! h
  have obs := (fit U qs).2.mp (le_trans ((fit T qs).2.mpr good) h)
  exact diff (eq_of_subset_of_card_le (keep U bu.2.1 su obs) (by rw [bu.2.2, binary.2.2]))

end SparseQuest
