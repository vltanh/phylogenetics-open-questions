module

public import HDPermutation.Automaton

@[expose] public section

noncomputable section

open scoped Classical

namespace HDPermutation


theorem arcRow_h_iff {V : Type*} [DecidableEq V] (e : V × V) (v : V) :
    arcRow e v = .h ↔ v = e.1 := by
  unfold arcRow
  split_ifs <;> simp_all

theorem arcRow_d_iff {V : Type*} [DecidableEq V] (e : V × V)
    (hne : e.1 ≠ e.2) (v : V) : arcRow e v = .d ↔ v = e.2 := by
  unfold arcRow
  split_ifs <;> simp_all

theorem arcRow_ne_gap {V : Type*} [DecidableEq V] (e : V × V) (v : V) :
    arcRow e v ≠ .gap := by
  unfold arcRow
  split_ifs <;> decide

theorem degap_arcRow {V : Type*} [DecidableEq V] (e : V × V) (w : List V) :
    degap (w.map (arcRow e)) = w.map (arcRow e) := by
  unfold degap
  apply List.filter_eq_self.mpr
  intro a ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  simp [arcRow_ne_gap]

/-- Every encoded taxon has the motif exactly when its arc is consecutive. -/
theorem encoded_HasHD_iff {V : Type*} [DecidableEq V]
    (e : V × V) (hne : e.1 ≠ e.2) (w : List V) :
    HasHD (w.map (arcRow e)) ↔ e ∈ edgeList w := by
  induction w with
  | nil => simp [HasHD, edgeList]
  | cons x xs ih =>
      cases xs with
      | nil => simp [HasHD, edgeList]
      | cons y ys =>
          simp only [List.map_cons, HasHD, List.head?_cons, Option.some.injEq,
            arcRow_h_iff, arcRow_d_iff e hne, edgeList, List.mem_cons] at *
          constructor
          · rintro (⟨hx, hy⟩ | hh)
            · left
              exact Prod.ext hx.symm hy.symm
            · exact Or.inr (ih.mp hh)
          · rintro (he | hh)
            · cases he
              exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (ih.mpr hh)

theorem encoded_hit_iff {V : Type*} [DecidableEq V]
    (e : V × V) (hne : e.1 ≠ e.2) (w : List V) :
    run .clear (w.map (arcRow e)) = .seen ↔ e ∈ edgeList w := by
  rw [automaton_correct, degap_arcRow, encoded_HasHD_iff e hne]

theorem edge_fst_mem {V : Type*} (w : List V) :
    ∀ e ∈ edgeList w, e.1 ∈ w := by
  induction w with
  | nil => simp [edgeList]
  | cons x xs ih =>
      cases xs with
      | nil => simp [edgeList]
      | cons y ys =>
          intro e he
          simp only [edgeList, List.mem_cons] at he
          rcases he with rfl | he
          · simp
          · exact List.mem_cons_of_mem x (ih e he)

theorem edgeList_nodup {V : Type*} (w : List V) (hw : w.Nodup) :
    (edgeList w).Nodup := by
  induction w with
  | nil => simp [edgeList]
  | cons x xs ih =>
      have hparts := List.nodup_cons.mp hw
      cases xs with
      | nil => simp [edgeList]
      | cons y ys =>
          apply List.nodup_cons.mpr
          refine ⟨?_, ih hparts.2⟩
          intro hmem
          exact hparts.1 (edge_fst_mem (y :: ys) (x, y) hmem)

theorem edgeList_length {V : Type*} (w : List V) :
    (edgeList w).length = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [edgeList, List.length_cons] at *
          omega

theorem hitArcs_eq {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2) (w : List V) :
    hitArcs E w = E ∩ (edgeList w).toFinset := by
  classical
  ext e
  simp only [hitArcs, Finset.mem_filter, Finset.mem_inter, List.mem_toFinset]
  constructor
  · rintro ⟨he, hh⟩
    exact ⟨he, (encoded_hit_iff e (hloop e he) w).mp hh⟩
  · rintro ⟨he, hh⟩
    exact ⟨he, (encoded_hit_iff e (hloop e he) w).mpr hh⟩

theorem motifScore_eq {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2) (w : List V) :
    motifScore E w = (E ∩ (edgeList w).toFinset).card := by
  unfold motifScore
  rw [hitArcs_eq E hloop]

theorem motifScore_le {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (w : List V) (hw : w.Nodup) : motifScore E w ≤ w.length - 1 := by
  rw [motifScore_eq E hloop]
  calc
    (E ∩ (edgeList w).toFinset).card ≤ (edgeList w).toFinset.card :=
      Finset.card_le_card Finset.inter_subset_right
    _ = (edgeList w).length := List.toFinset_card_of_nodup (edgeList_nodup w hw)
    _ = w.length - 1 := edgeList_length w

/-- At the maximum possible score, the order is exactly a Hamiltonian path. -/
theorem maximal_score_iff {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (w : List V) (hw : w.Nodup) :
    w.length - 1 ≤ motifScore E w ↔ HamiltonianOrder E w := by
  classical
  have hcard : (edgeList w).toFinset.card = w.length - 1 := by
    rw [List.toFinset_card_of_nodup (edgeList_nodup w hw), edgeList_length]
  rw [motifScore_eq E hloop]
  constructor
  · intro h e he
    have heq : E ∩ (edgeList w).toFinset = (edgeList w).toFinset :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa [hcard] using h)
    have hm : e ∈ E ∩ (edgeList w).toFinset := by
      rw [heq]
      exact List.mem_toFinset.mpr he
    exact (Finset.mem_inter.mp hm).1
  · intro h
    have hsub : (edgeList w).toFinset ⊆ E := by
      intro e he
      exact h e (List.mem_toFinset.mp he)
    rw [Finset.inter_eq_right.mpr hsub, hcard]

/-- Parsimonious equality: integer tail count, not a claim about observed thresholds. -/
theorem tailCount_eq_hamiltonian (n : ℕ)
    (E : Finset (Fin (n + 1) × Fin (n + 1)))
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) : tailCount n E n = hamiltonianCount n E := by
  classical
  unfold tailCount hamiltonianCount
  congr 1
  apply Finset.filter_congr
  intro p _
  have hp : (List.ofFn p).Nodup := List.nodup_ofFn_ofInjective p.injective
  simpa using maximal_score_iff E hloop (List.ofFn p) hp

end HDPermutation
