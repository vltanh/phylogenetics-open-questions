module

public import DenseLevelTwo.Defs

@[expose] public section

namespace DenseLevelTwo

open Finset

theorem rank_injective (n : ℕ) : Function.Injective (@rank n) := by
  intro a b h
  rcases a with (a | a) <;> rcases b with (b | b)
  · exact congrArg Sum.inl (Fin.ext h)
  · rcases b with (b | b) <;> simp [rank] at h <;> omega
  · rcases a with (a | a) <;> simp [rank] at h <;> omega
  · rcases a with (a | a) <;> rcases b with (b | b) <;> simp [rank] at h
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext (by omega))
    · have ha := a.isLt
      omega
    · have hb := b.isLt
      omega
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (Fin.ext (by omega))

theorem pairing_support {A : Type*} [DecidableEq A] (a b c d : A) :
    support (pairing a b c d) = {a, b, c, d} := by
  ext x
  simp [support, pairing, or_left_comm]

theorem ordered_fillers_dense (n : ℕ) : dense (orderedFillers n) := by
  intro s hs
  let rel (a b : Taxon n) : Prop := rank a ≤ rank b
  let _ : IsTrans (Taxon n) rel := ⟨fun _ _ _ => Nat.le_trans⟩
  let _ : Std.Antisymm rel := ⟨fun a b ha hb => rank_injective n (Nat.le_antisymm ha hb)⟩
  let _ : Std.Total rel := ⟨fun a b => Nat.le_total (rank a) (rank b)⟩
  have hlength : (s.sort rel).length = 4 := (length_sort rel).trans hs
  obtain ⟨a, b, c, d, h⟩ := List.length_eq_four.mp hlength
  have hsorted := pairwise_sort (s := s) rel
  have hdistinct := sort_nodup (s := s) rel
  rw [h] at hsorted hdistinct
  have hs' := sort_toFinset s rel
  rw [h] at hs'
  simp [List.pairwise_cons, List.nodup_cons, rel] at hsorted hdistinct
  have hab : rank a < rank b := lt_of_le_of_ne hsorted.1.1 (fun h => hdistinct.1.1 (rank_injective n h))
  have hbc : rank b < rank c := lt_of_le_of_ne hsorted.2.1.1 (fun h => hdistinct.2.1.1 (rank_injective n h))
  have hcd : rank c < rank d := lt_of_le_of_ne hsorted.2.2 (fun h => hdistinct.2.2 (rank_injective n h))
  refine ⟨pairing a b c d, ⟨a,b,c,d,hab,hbc,hcd,rfl⟩, ?_⟩
  simpa [pairing_support] using hs'

private theorem dense_of_subset {A : Type*} [DecidableEq A] {Q R : Set (Quartet A)}
    (hQ : dense Q) (hQR : Q ⊆ R) : dense R := by
  intro s h
  obtain ⟨q, hq, hs⟩ := hQ s h
  exact ⟨q, hQR hq, hs⟩

theorem reduction_is_dense {n : ℕ} (G : SimpleGraph (Fin n)) : dense (reduce G) := by
  exact dense_of_subset (ordered_fillers_dense n) Set.subset_union_right

theorem two_cell_reduction_is_dense {n : ℕ} (G : SimpleGraph (Fin n)) : dense (reduceTwo G) := by
  exact dense_of_subset (ordered_fillers_dense n) Set.subset_union_right

private theorem list_hits_crossing {V : Type*} (adj : V → V → Prop)
    (side : V → Bool) (w : V)
    (hcut : ∀ a b, adj a b → side a ≠ side b → w = a ∨ w = b)
    (l : List V) (a b : V) (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hsteps : steps adj l) (hside : side a ≠ side b) : w ∈ l := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    have hxa : x = a := Option.some.inj ha
    subst a
    cases xs with
    | nil => simp at hb; subst b; exact (hside rfl).elim
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ : adj x y ∧ steps adj (y :: ys) := hsteps
      by_cases h : side x = side y
      · have hl : (y :: ys).getLast? = some b := by simpa using hb
        exact List.mem_cons.mpr (Or.inr (ih y b rfl hl hrest (h ▸ hside)))
      · rcases hcut x y hxy h with rfl | rfl
        · simp
        · simp

theorem two_crossing_paths_impossible {V : Type*} (adj : V → V → Prop)
    (side : V → Bool) (w : V)
    (hcut : ∀ a b, adj a b → side a ≠ side b → w = a ∨ w = b)
    {a b c d : V} {p q : List V}
    (hab : side a ≠ side b) (hcd : side c ≠ side d)
    (hp : path adj a b p) (hq : path adj c d q) :
    ∃ x, x ∈ p ∧ x ∈ q := by
  exact ⟨w,
    list_hits_crossing adj side w hcut p a b hp.2.1 hp.2.2.1 hp.2.2.2 hab,
    list_hits_crossing adj side w hcut q c d hq.2.1 hq.2.2.1 hq.2.2.2 hcd⟩

theorem bridge_crossing_paths_meet {A : Type*} (N : Network A)
    (e : Fin N.edgeCount) {a b c d : Fin N.vertexCount} {p q : List (Fin N.vertexCount)}
    (ha : Relation.ReflTransGen (N.without e) (N.ends e).1 a)
    (hb : ¬ Relation.ReflTransGen (N.without e) (N.ends e).1 b)
    (hc : Relation.ReflTransGen (N.without e) (N.ends e).1 c)
    (hd : ¬ Relation.ReflTransGen (N.without e) (N.ends e).1 d)
    (hp : path N.edgeAdj a b p) (hq : path N.edgeAdj c d q) :
    ∃ x, x ∈ p ∧ x ∈ q := by
  classical
  let side := fun v => decide (Relation.ReflTransGen (N.without e) (N.ends e).1 v)
  apply two_crossing_paths_impossible N.edgeAdj side (N.ends e).1 ?_
    (by simp [side, ha, hb]) (by simp [side, hc, hd]) hp hq
  intro x y hxy hside
  obtain ⟨f, hf⟩ := hxy
  by_cases he : f = e
  · subst f
    exact hf.imp (congrArg Prod.fst) (congrArg Prod.fst)
  · have hforward : N.without e x y := ⟨f, he, hf⟩
    have hbackward : N.without e y x := ⟨f, he, hf.symm⟩
    have hsame : Relation.ReflTransGen (N.without e) (N.ends e).1 x ↔
        Relation.ReflTransGen (N.without e) (N.ends e).1 y :=
      ⟨fun h => h.tail hforward, fun h => h.tail hbackward⟩
    exact (hside (by simp [side, hsame])).elim

end DenseLevelTwo
