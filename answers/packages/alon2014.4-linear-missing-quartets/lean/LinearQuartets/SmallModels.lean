module
public import LinearQuartets.Finite

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private theorem cell5_injective : Function.Injective cell5 := by
  intro a b h
  have hh : ∀ a b : Fin 5, cell5 a = cell5 b → a = b := by decide +kernel
  exact hh a b h

private theorem cell6_injective : Function.Injective cell6 := by
  intro a b h
  have he := congrArg taxa h
  simp only [cell6,taxa_order] at he
  have hh : Function.Injective supports6 := by decide +kernel
  exact hh he

theorem cell5_surjective (c : Cell 5) : ∃ i : Fin 5, cell5 i = c := by
  have h : ∀ s : Finset (Fin 5), s.card = 4 → ∃ i : Fin 5, taxa (cell5 i) = s := by
    decide +kernel
  obtain ⟨i,hi⟩ := h (taxa c) (taxa_card c)
  exact ⟨i,taxa_inj hi⟩

theorem cell6_surjective (c : Cell 6) : ∃ i : Fin 15, cell6 i = c := by
  have h : ∀ s : Finset (Fin 6), s.card = 4 → ∃ i : Fin 15, supports6 i = s := by
    decide +kernel
  obtain ⟨i,hi⟩ := h (taxa c) (taxa_card c)
  refine ⟨i,taxa_inj ?_⟩
  simpa only [cell6,taxa_order] using hi

noncomputable def index5 (c : Cell 5) : Fin 5 := Classical.choose (cell5_surjective c)
noncomputable def index6 (c : Cell 6) : Fin 15 := Classical.choose (cell6_surjective c)

@[simp] theorem cell5_index (c : Cell 5) : cell5 (index5 c) = c := Classical.choose_spec (cell5_surjective c)
@[simp] theorem cell6_index (c : Cell 6) : cell6 (index6 c) = c := Classical.choose_spec (cell6_surjective c)
@[simp] theorem index5_cell (i : Fin 5) : index5 (cell5 i) = i := cell5_injective (cell5_index _)
@[simp] theorem index6_cell (i : Fin 15) : index6 (cell6 i) = i := cell6_injective (cell6_index _)

noncomputable def ofRow5 (r : Fin 15) : System 5 := fun c => fiveRows r (index5 c)
noncomputable def ofRow6 (r : Fin 105) : System 6 := fun c => sixRows r (index6 c)
@[simp] theorem ofRow5_cell (r : Fin 15) (i : Fin 5) : ofRow5 r (cell5 i) = fiveRows r i := by simp [ofRow5]
@[simp] theorem ofRow6_cell (r : Fin 105) (i : Fin 15) : ofRow6 r (cell6 i) = sixRows r i := by simp [ofRow6]

private theorem scope56_surjective (e : Scope 5 6) : ∃ a : Fin 6, a.succAboveOrderEmb = e := by
  have h : ∀ s : Finset (Fin 6), s.card = 5 →
      ∃ a : Fin 6, taxa a.succAboveOrderEmb = s := by decide +kernel
  obtain ⟨a,ha⟩ := h (taxa e) (taxa_card e)
  exact ⟨a,taxa_inj ha⟩

theorem five_indices_map (a : Fin 6) (j : Fin 5) :
    (cell5 j).trans a.succAboveOrderEmb = cell6 (fiveIndices a j) := by
  apply taxa_inj
  rw [cell6, taxa_order]
  fin_cases a <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem projections_are_five_rows :
    ∀ r : Fin 105, ∀ a : Fin 6, ∃ s : Fin 15,
      ∀ j : Fin 5, sixRows r (fiveIndices a j) = fiveRows s j := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem five_rows_are_projections :
    ∀ a : Fin 6, ∀ s : Fin 15, ∃ r : Fin 105,
      ∀ j : Fin 5, sixRows r (fiveIndices a j) = fiveRows s j := by decide +kernel

theorem ofRow5_treeLike (r : Fin 15) : TreeLike (ofRow5 r) := by
  intro e
  rw [scope_self e]
  refine ⟨r,?_⟩
  funext i
  exact ofRow5_cell r i

theorem ofRow6_treeLike (r : Fin 105) : TreeLike (ofRow6 r) := by
  intro e
  obtain ⟨a,rfl⟩ := scope56_surjective e
  obtain ⟨s,hs⟩ := projections_are_five_rows r a
  refine ⟨s,?_⟩
  funext j
  simpa only [row,five_indices_map,ofRow6_cell] using hs j

theorem treeLike5_classification (Q : System 5) (hQ : TreeLike Q) :
    ∃ r : Fin 15, ∀ i : Fin 5, Q (cell5 i) = fiveRows r i := by
  obtain ⟨r,hr⟩ := hQ ((OrderIso.refl (Fin 5)).toOrderEmbedding)
  exact ⟨r, fun i => congrFun hr i⟩

theorem treeLike6_classification (Q : System 6) (hQ : TreeLike Q) :
    ∃ r : Fin 105, ∀ i : Fin 15, Q (cell6 i) = sixRows r i := by
  have hl : LocalFits sixRows fiveMasks (fun i => Q (cell6 i)) := by
    intro S hS
    obtain ⟨a,_,rfl⟩ := mem_image.mp hS
    obtain ⟨s,hs⟩ := hQ a.succAboveOrderEmb
    obtain ⟨r,hr⟩ := five_rows_are_projections a s
    refine ⟨r,?_⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have he := congrFun hs j
    simpa only [row,five_indices_map] using (hr j).trans he.symm
  obtain ⟨r,hr⟩ := six_local_classification (fun i => Q (cell6 i)) hl
  exact ⟨r, fun i => (hr i (mem_univ i)).symm⟩

private theorem localFits_of_three {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (D : Finset (Fin k)) (q : Fin k → Fin 3)
    (h : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      ∃ r, R r a = q a ∧ R r b = q b ∧ R r c = q c) :
    LocalFits R (triples D) q := by
  intro S hS
  have hs := mem_powersetCard.mp hS
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hs.2
  obtain ⟨r,ha,hb,hc⟩ := h a (hs.1 (by simp)) b (hs.1 (by simp)) c (hs.1 (by simp))
  refine ⟨r,?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private theorem option_some_getD {α : Type*} (p : Option α) (d : α) (h : p ≠ none) :
    p = some (p.getD d) := by cases p <;> simp_all

private theorem three_fits5 (P : PartialSystem 5) (hP : ThreeCompatible P)
    (D : Finset (Fin 5)) (hd : ∀ i ∈ D, P (cell5 i) ≠ none) :
    LocalFits fiveRows (triples D) (fun i => (P (cell5 i)).getD 0) := by
  apply localFits_of_three
  intro a ha b hb c hc
  obtain ⟨Q,hQ,hqa,hqb,hqc⟩ := hP (cell5 a) (cell5 b) (cell5 c) _ _ _
    (option_some_getD _ _ (hd a ha)) (option_some_getD _ _ (hd b hb))
    (option_some_getD _ _ (hd c hc))
  obtain ⟨r,hr⟩ := treeLike5_classification Q hQ
  exact ⟨r,(hr a).symm.trans hqa,(hr b).symm.trans hqb,(hr c).symm.trans hqc⟩

theorem three_fits6 (P : PartialSystem 6) (hP : ThreeCompatible P)
    (D : Finset (Fin 15)) (hd : ∀ i ∈ D, P (cell6 i) ≠ none) :
    LocalFits sixRows (triples D) (fun i => (P (cell6 i)).getD 0) := by
  apply localFits_of_three
  intro a ha b hb c hc
  obtain ⟨Q,hQ,hqa,hqb,hqc⟩ := hP (cell6 a) (cell6 b) (cell6 c) _ _ _
    (option_some_getD _ _ (hd a ha)) (option_some_getD _ _ (hd b hb))
    (option_some_getD _ _ (hd c hc))
  obtain ⟨r,hr⟩ := treeLike6_classification Q hQ
  exact ⟨r,(hr a).symm.trans hqa,(hr b).symm.trans hqb,(hr c).symm.trans hqc⟩

/-- At most one missing entry suffices for five-taxon completion from triples. -/
theorem local_five_exists (P : PartialSystem 5) (hP : ThreeCompatible P)
    (hu : ∀ a b, P a = none → P b = none → a = b) :
    ∃ Q : System 5, TreeLike Q ∧ Extends Q P := by
  classical
  by_cases hm : ∃ m : Fin 5, P (cell5 m) = none
  · obtain ⟨m,hm⟩ := hm
    have hd : ∀ i ∈ univ.erase m, P (cell5 i) ≠ none := by
      intro i hi he
      exact (mem_erase.mp hi).1 (cell5_injective (hu _ _ he hm))
    obtain ⟨r,hr⟩ := five_hole_extension m _ (three_fits5 P hP _ hd)
    refine ⟨ofRow5 r,ofRow5_treeLike r,?_⟩
    intro c v hv
    obtain ⟨i,rfl⟩ := cell5_surjective c
    have hi : i ≠ m := by rintro rfl; rw [hm] at hv; contradiction
    simp only [ofRow5_cell,hr i (mem_erase.mpr ⟨hi,mem_univ i⟩),hv,Option.getD_some]
  · have hd : ∀ i ∈ (univ : Finset (Fin 5)), P (cell5 i) ≠ none := by
      intro i _ hi
      exact hm ⟨i,hi⟩
    obtain ⟨r,hr⟩ := five_full_extension _ (three_fits5 P hP _ hd)
    refine ⟨ofRow5 r,ofRow5_treeLike r,?_⟩
    intro c v hv
    obtain ⟨i,rfl⟩ := cell5_surjective c
    simp only [ofRow5_cell,hr i (mem_univ i),hv,Option.getD_some]

/-- Four observed entries determine a five-taxon tree uniquely. -/
theorem local_five_unique (P : PartialSystem 5)
    (hu : ∀ a b, P a = none → P b = none → a = b)
    (Q R : System 5) (hQ : TreeLike Q) (hR : TreeLike R)
    (heQ : Extends Q P) (heR : Extends R P) : Q = R := by
  classical
  have pivot : ∃ m : Fin 5, ∀ i, i ≠ m → P (cell5 i) ≠ none := by
    by_cases hm : ∃ m : Fin 5, P (cell5 m) = none
    · obtain ⟨m,hm⟩ := hm
      refine ⟨m,?_⟩
      intro i hi he
      exact hi (cell5_injective (hu _ _ he hm))
    · exact ⟨0, fun i _ hi => hm ⟨i,hi⟩⟩
  obtain ⟨m,hm⟩ := pivot
  obtain ⟨r,hr⟩ := treeLike5_classification Q hQ
  obtain ⟨s,hs⟩ := treeLike5_classification R hR
  have hrs : r = s := five_rows_unique r s m (by
    intro i hi
    have hv := option_some_getD (P (cell5 i)) 0 (hm i hi)
    exact (hr i).symm.trans ((heQ _ _ hv).trans ((heR _ _ hv).symm.trans (hs i))))
  subst s
  funext c
  obtain ⟨i,rfl⟩ := cell5_surjective c
  exact (hr i).trans (hs i).symm

/-- The only nontrivial finite ingredient: six taxa and one missing quartet. -/
theorem local_six_exists (P : PartialSystem 6) (hP : ThreeCompatible P)
    (hu : ∀ a b, P a = none → P b = none → a = b)
    (hm : ∃ a, P a = none) :
    ∃ Q : System 6, TreeLike Q ∧ Extends Q P := by
  obtain ⟨c,hc⟩ := hm
  obtain ⟨m,rfl⟩ := cell6_surjective c
  have hd : ∀ i ∈ univ.erase m, P (cell6 i) ≠ none := by
    intro i hi he
    exact (mem_erase.mp hi).1 (cell6_injective (hu _ _ he hc))
  obtain ⟨r,hr⟩ := six_hole_extension m _ (three_fits6 P hP _ hd)
  refine ⟨ofRow6 r,ofRow6_treeLike r,?_⟩
  intro c v hv
  obtain ⟨i,rfl⟩ := cell6_surjective c
  have hi : i ≠ m := by rintro rfl; rw [hc] at hv; contradiction
  simp only [ofRow6_cell,hr i (mem_erase.mpr ⟨hi,mem_univ i⟩),hv,Option.getD_some]

end LinearQuartets
