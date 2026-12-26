module

public import TemporalRefinement.Certificates

@[expose] public noncomputable section
namespace TemporalRefinement

/-- The core leaf has label `none`, and each potential donor has label `some i`. Each
row prescribes its core-donor cherry and attaches all other leaves to the root. -/
def starSiblings {m : ℕ} (row : Fin m) : Option (Fin m) → Finset (Option (Fin m))
  | none => {some row}
  | some j => if j = row then {none} else
      ((Finset.univ.erase j).erase row).image some

def StarCover {m : ℕ} (pick : Option (Fin m)) (D : Finset (Option (Fin m))) : Prop :=
  ∀ row : Fin m, Covered (fun i => starSiblings i pick) D row

theorem star_center_cover {m : ℕ} (D : Finset (Option (Fin m))) :
    StarCover none D ↔ (Finset.univ.image some) ⊆ D := by
  constructor
  · intro h a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,hxD⟩ := h i
    have he : x = some i := Finset.mem_singleton.mp hx
    rwa [he] at hxD
  · intro h row
    exact ⟨some row, Finset.mem_singleton_self _, h (Finset.mem_image_of_mem _ (Finset.mem_univ row))⟩

theorem star_center_cover_card {m : ℕ} (D : Finset (Option (Fin m))) (h : StarCover none D) :
    m ≤ D.card := by
  have hb := Finset.card_le_card ((star_center_cover D).mp h)
  simpa [Finset.card_image_of_injective _ (Option.some_injective (Fin m))] using hb

private theorem star_donor_other {m : ℕ} {j row : Fin m} {D : Finset (Option (Fin m))}
    (hr : j ≠ row) (h : StarCover (some j) D) :
    ∃ a : Fin m, a ≠ j ∧ a ≠ row ∧ some a ∈ D := by
  obtain ⟨x,hx,hxD⟩ := h row
  simp only [starSiblings, ite_eq_right hr] at hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
  exact ⟨a,ha.2,ha.1,hxD⟩

theorem star_donor_cover_card {m : ℕ} (hm : 2 ≤ m) (j : Fin m)
    (D : Finset (Option (Fin m))) (h : StarCover (some j) D) :
    3 ≤ D.card := by
  obtain ⟨x,hx,hxD⟩ := h j
  have hnone : none ∈ D := by
    have he : starSiblings j (some j) = {none} := by simp [starSiblings]
    change x ∈ starSiblings j (some j) at hx
    rw [he, Finset.mem_singleton] at hx
    rwa [hx] at hxD
  have hother : ∃ row : Fin m, j ≠ row := by
    by_contra! hz
    have hs : Finset.univ ⊆ ({j} : Finset (Fin m)) := fun i _ =>
      Finset.mem_singleton.mpr (hz i).symm
    have hb := Finset.card_le_card hs
    simp at hb
    omega
  obtain ⟨row,hrow⟩ := hother
  obtain ⟨a,ha,_,haD⟩ := star_donor_other hrow h
  obtain ⟨b,_,hb,hbD⟩ := star_donor_other ha.symm h
  have hsub : ({none, some a, some b} : Finset (Option (Fin m))) ⊆ D :=
    Finset.insert_subset hnone (Finset.insert_subset haD (Finset.singleton_subset_iff.mpr hbD))
  have hcard : ({none, some a, some b} : Finset (Option (Fin m))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simpa using hb.symm),
      Finset.card_singleton]
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem star_donor_cover_three {m : ℕ} {j a b : Fin m}
    (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) :
    StarCover (some j) {none, some a, some b} := by
  intro row
  by_cases hj : j = row
  · exact ⟨none, by simp [starSiblings,hj], by simp⟩
  · by_cases hr : a = row
    · exact ⟨some b, by simp [starSiblings,hj, hb, show b ≠ row by simpa [← hr] using hab.symm], by simp⟩
    · exact ⟨some a, by simp [starSiblings,hj,ha,hr], by simp⟩

theorem star_first_pick_exceeds_binary_cap {m : ℕ} (hm : 3 ≤ m)
    (pick : Option (Fin m)) (D : Finset (Option (Fin m))) (h : StarCover pick D) :
    2 < D.card := by
  cases pick with
  | none => exact lt_of_lt_of_le (by omega : 2 < m) (star_center_cover_card D h)
  | some j => exact star_donor_cover_card (by omega) j D h

end TemporalRefinement
