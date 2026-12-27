module
public import SparseQuest.Witness
import SparseQuest.Cross

@[expose] public noncomputable section
namespace SparseQuest
open Finset

private lemma exclusion {α : Type*} [DecidableEq α] (T U : Finset (Split α))
    (ct : CompatibleSet T) (cu : CompatibleSet U)
    {A B : Split α} (a : A ∈ T) (b : B ∈ U) (o : Query α)
    (ht : Displays T o) (hu : Displays U o) : ¬ Witnesses o.1 A B := by
  obtain ⟨C, c, hc⟩ := ht
  obtain ⟨D, d, hd⟩ := hu
  unfold Witnesses
  cases ha : restrictSplit A o.1 with
  | none => simp
  | some u =>
    cases hb : restrictSplit B o.1 with
    | none => simp
    | some v =>
      have eq := compatible_restrictions A C o.1 u o.2 (ct A a C c) ha hc
      have eq' := compatible_restrictions B D o.1 v o.2 (cu B b D d) hb hd
      exact not_not.mpr (eq.trans eq'.symm)

private lemma score_count {α : Type*} [DecidableEq α]
    (T U : Finset (Split α)) (A B : Split α)
    (excl : ∀ o, Displays T o → Displays U o → ¬ Witnesses o.1 A B)
    (qs : List (Query α)) :
    score U qs + qs.length ≤ score T qs +
      ((qs.map Prod.fst).filter fun q => decide (¬ Witnesses q A B)).length +
      2 * (qs.filter (fun o => decide
        (¬ (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty))).length := by
  classical
  have hit (o : Query α) :
      (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty ↔ Displays T o := by
    simp [Finset.Nonempty, Displays]
  unfold score
  induction qs with
  | nil => simp
  | cons o qs ih =>
    have ht := excl o
    simp only [List.map_cons, List.filter_cons, List.length_cons, hit o]
    by_cases t : Displays T o <;> by_cases u : Displays U o <;>
      by_cases w : Witnesses o.1 A B <;> simp [t, u, w] at ih ⊢ <;> first | omega | tauto

private lemma nonwitness_bound {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (A B : Split α) (qs : List (Query α))
    (distinct : (qs.map Prod.fst).Nodup) (observed : ∀ o ∈ qs, o.1 ∈ S) :
    ((qs.map Prod.fst).filter fun q => decide (¬ Witnesses q A B)).length +
      (S.filter fun q => Witnesses q A B).card ≤ S.card := by
  let p := fun q => decide (¬ Witnesses q A B)
  have sub : ((qs.map Prod.fst).filter p).toFinset ⊆ S.filter (fun q => ¬ Witnesses q A B) := by
    intro q hq
    obtain ⟨hqs, hn⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hqs
    exact mem_filter.mpr ⟨observed o ho, of_decide_eq_true hn⟩
  rw [← List.toFinset_card_of_nodup (distinct.filter p), add_comm]
  exact (Nat.add_le_add_left (card_le_card sub) _).trans
    (card_filter_add_card_filter_not (s := S) (fun q => Witnesses q A B)).le

theorem transversalGap {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T U : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (treeT : BinarySystem V r T) (treeU : BinarySystem V r U)
    (admitT : T ⊆ X) (admitU : U ⊆ X) (diff : U ≠ T)
    (S : Finset (Finset α)) (d e z : ℕ)
    (witnesses : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      d ≤ (S.filter (fun q => Witnesses q A B)).card)
    (qs : List (Query α)) (distinct : (qs.map Prod.fst).Nodup)
    (observed : ∀ o ∈ qs, o.1 ∈ S)
    (wrong : (qs.filter (fun o => decide
      (¬ (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty))).length ≤ e)
    (omitted : S.card - qs.length ≤ z) :
    score U qs + d ≤ score T qs + 2 * e + z := by
  obtain ⟨A, a, B, b, h⟩ := cross_conflict V r T U inV enough treeT treeU diff
  have separated := witnesses A (admitT a) B (admitU b) h
  have length := nonwitness_bound S A B qs distinct observed
  have loss := score_count T U A B (exclusion T U treeT.2.1 treeU.2.1 a b) qs
  omega

theorem transversalMargin {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T U : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (treeT : BinarySystem V r T) (treeU : BinarySystem V r U)
    (admitT : T ⊆ X) (admitU : U ⊆ X) (diff : U ≠ T)
    (S : Finset (Finset α)) (d e z : ℕ)
    (supports : ∀ q ∈ S, q.card = 4 ∧ q ⊆ V)
    (witnesses : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      d ≤ (S.filter (fun q => Witnesses q A B)).card)
    (qs : List (Query α)) (distinct : (qs.map Prod.fst).Nodup)
    (observed : ∀ o ∈ qs, o.1 ∈ S)
    (wrong : (qs.filter (fun o => decide
      (¬ (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty))).length ≤ e)
    (omitted : S.card - qs.length ≤ z) (margin : 2 * e + z < d) :
    score U qs < score T qs := by
  have _ := supports
  have gap := transversalGap V r X T U inV enough treeT treeU admitT admitU diff S d e z
    witnesses qs distinct observed wrong omitted
  omega

end SparseQuest
