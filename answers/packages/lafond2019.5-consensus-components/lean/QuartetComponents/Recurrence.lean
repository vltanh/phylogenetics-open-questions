module

public import QuartetComponents.Defs

@[expose] public noncomputable section

open scoped Classical BigOperators
namespace QuartetComponents

private theorem labels_ne_empty {n : ℕ} (t : Shape n) : t.labels ≠ [] := by
  induction t with
  | leaf x => simp [Shape.labels]
  | fork l r ihl ihr => simp [Shape.labels, ihl, ihr]

private theorem realizes_leaf_list {n : ℕ} (xs : List (Fin n)) (hxs : xs ≠ []) :
    ∃ t : Shape n, t.labels = xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : xs = []
    · subst xs
      exact ⟨.leaf x, rfl⟩
    · obtain ⟨t, ht⟩ := ih hx
      exact ⟨.fork (.leaf x) t, by simp [Shape.labels, ht]⟩

private theorem tripWeight_le_total {n : ℕ} (w : Weights n) (L R : Finset (Fin n)) :
    tripWeight w L R ≤ ∑ Q : Quad n, ∑ j : Fin 3, w Q j := by
  unfold tripWeight
  apply Finset.sum_le_sum
  intro Q _
  apply Finset.sum_le_sum
  intro j _
  split <;> simp

private theorem accumulation_bound {n : ℕ} (w : Weights n) (t : Shape n) :
    accumulate w t + (∑ Q : Quad n, ∑ j : Fin 3, w Q j) ≤
      t.labels.length * ∑ Q : Quad n, ∑ j : Fin 3, w Q j := by
  induction t with
  | leaf x => simp [accumulate, Shape.labels]
  | fork l r ihl ihr =>
    simp only [accumulate, Shape.labels, List.length_append, Nat.add_mul]
    have htrip := tripWeight_le_total w l.labels.toFinset r.labels.toFinset
    omega

private theorem scoreSet_bounded {n : ℕ} (w : Weights n) (U : Finset (Fin n)) :
    BddAbove (scoreSet w U) := by
  refine ⟨U.card * ∑ Q : Quad n, ∑ j : Fin 3, w Q j, ?_⟩
  rintro z ⟨t, hnd, hU, rfl⟩
  have hlen : t.labels.length = U.card := by rw [← hU, List.toFinset_card_of_nodup hnd]
  have h := accumulation_bound w t
  rw [hlen] at h
  omega

private theorem scoreSet_attained {n : ℕ} (w : Weights n) (U : Finset (Fin n)) (hu : U.Nonempty) :
    state w U ∈ scoreSet w U := by
  have hne : U.toList ≠ [] := by
    intro h
    have he := U.toList_toFinset
    rw [h] at he
    exact hu.ne_empty he.symm
  obtain ⟨t, ht⟩ := realizes_leaf_list U.toList hne
  have hnd : t.labels.Nodup := by rw [ht]; exact U.nodup_toList
  have hcover : t.labels.toFinset = U := by rw [ht, U.toList_toFinset]
  exact Nat.sSup_mem ⟨accumulate w t, t, hnd, hcover, rfl⟩ (scoreSet_bounded w U)

private theorem fork_disjoint {n : ℕ} (l r : Shape n) :
    (Shape.fork l r).labels.Nodup ↔ l.labels.Nodup ∧ r.labels.Nodup ∧
      Disjoint l.labels.toFinset r.labels.toFinset := by
  simp only [Shape.labels, List.nodup_append, Finset.disjoint_left, List.mem_toFinset]
  constructor
  · rintro ⟨hL, hR, h⟩
    exact ⟨hL, hR, fun _ hl hr => h _ hl _ hr rfl⟩
  · rintro ⟨hL, hR, h⟩
    refine ⟨hL, hR, ?_⟩
    intro x hx y hy heq
    subst y
    exact h hx hy

theorem recurrence (d : ℕ) (w : Weights d) (U : Finset (Fin d)) (hu : 2 ≤ U.card) :
    state w U = sSup {z : ℕ | ∃ A B : Finset (Fin d), A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = U ∧ z = state w A + state w B + tripWeight w A B} := by
  let candidates : Set ℕ := {z | ∃ A B : Finset (Fin d), A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A ∪ B = U ∧ z = state w A + state w B + tripWeight w A B}
  change state w U = sSup candidates
  have hcLe : ∀ z ∈ candidates, z ≤ state w U := by
    rintro z ⟨A, B, hA, hB, hdis, hunion, rfl⟩
    obtain ⟨l, hL, hl, hlscore⟩ := scoreSet_attained w A hA
    obtain ⟨r, hR, hr, hrscore⟩ := scoreSet_attained w B hB
    have hd : Disjoint l.labels.toFinset r.labels.toFinset := by rwa [hl, hr]
    refine le_csSup (scoreSet_bounded w U) ⟨.fork l r, (fork_disjoint l r).mpr ⟨hL, hR, hd⟩, ?_, ?_⟩
    · simp [Shape.labels, List.toFinset_append, hl, hr, hunion]
    · simp [accumulate, hl, hr, hlscore, hrscore]
  have hbdd : BddAbove candidates := ⟨state w U, hcLe⟩
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, hnd, hlabels, hscore⟩ := scoreSet_attained w U hU
  cases t with
  | leaf x =>
    have hcard : U.card = 1 := by rw [← hlabels]; simp [Shape.labels]
    omega
  | fork l r =>
    obtain ⟨hL,hR,hd⟩ := (fork_disjoint l r).mp hnd
    let A := l.labels.toFinset
    let B := r.labels.toFinset
    have nonempty_labels (t : Shape d) : t.labels.toFinset.Nonempty := by
      cases hs : t.labels with
      | nil => exact (labels_ne_empty t hs).elim
      | cons x xs => exact ⟨x, by simp⟩
    have hA : A.Nonempty := nonempty_labels l
    have hB : B.Nonempty := nonempty_labels r
    have huAB : A ∪ B = U := by simpa [Shape.labels, List.toFinset_append] using hlabels
    have hmem : state w A + state w B + tripWeight w A B ∈ candidates :=
      ⟨A, B, hA, hB, hd, huAB, rfl⟩
    apply le_antisymm _ (csSup_le ⟨_, hmem⟩ hcLe)
    refine le_trans ?_ (le_csSup hbdd hmem)
    have hl : accumulate w l ≤ state w A := le_csSup (scoreSet_bounded w A) ⟨l, hL, rfl, rfl⟩
    have hr : accumulate w r ≤ state w B := le_csSup (scoreSet_bounded w B) ⟨r, hR, rfl, rfl⟩
    rw [hscore]
    exact Nat.add_le_add_right (Nat.add_le_add hl hr) _

theorem accumulate_tripCount {n : ℕ} (w : Weights n) (t : Shape n) :
    accumulate w t = ∑ Q : Quad n, ∑ j : Fin 3, tripCount Q j t * w Q j := by
  induction t with
  | leaf x => simp [accumulate, tripCount]
  | fork l r ihl ihr =>
    simp only [accumulate, tripCount, tripWeight, ihl, ihr, Nat.add_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro Q _
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all

theorem doubleScore_of_two_anchors {n : ℕ} (w : Weights n) (t : Shape n) (r : Quad n → Fin 3)
    (hanchors : ∀ Q j, tripCount Q j t = if r Q = j then 2 else 0) :
    accumulate w t = 2 * ∑ Q : Quad n, w Q (r Q) := by
  rw [accumulate_tripCount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  simp only [hanchors]
  rw [Finset.sum_eq_single (r Q)]
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · simp

end QuartetComponents
