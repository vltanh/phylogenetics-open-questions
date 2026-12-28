module
public import TreeCover.Defs

public section
open scoped BigOperators
open Finset
namespace TreeCover

theorem mask_covers_exact {α : Type} [DecidableEq α] (R : Finset α)
    (F : Finset (Finset α)) (k : ℕ) (contained : ∀ M ∈ F, M ⊆ R) :
    countMaskCovers R F k =
      (((Finset.univ : Finset (Fin k → F)).filter
        (fun tuple => ∀ e ∈ R, ∃ i, e ∈ (tuple i).val)).card : ℤ) := by
  classical
  let misses (e : α) : Finset (Fin k → F) :=
    Finset.univ.filter (fun tuple => ∀ i, e ∉ (tuple i).val)
  have observation : (R.inf fun e => (misses e)ᶜ) =
      Finset.univ.filter (fun tuple : Fin k → F => ∀ e ∈ R, ∃ i, e ∈ (tuple i).val) := by
    ext tuple
    simp [Finset.mem_inf, misses]
  rw [← observation, Finset.inclusion_exclusion_card_inf_compl]
  unfold countMaskCovers
  refine Finset.sum_bij' (fun Y _ => R \ Y) (fun Y _ => R \ Y) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro Y hY
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro Y hY
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hY)
  · intro Y hY
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hY)
  · intro Y hY
    let allowed := F.attach.filter (fun M : F => M.val ⊆ Y)
    have tuples : ((R \ Y).inf misses) = Fintype.piFinset (fun _ : Fin k => allowed) := by
      ext tuple
      simp only [Finset.mem_inf, misses, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed, Finset.mem_attach]
      constructor
      · intro h i e he
        by_contra excluded
        exact h e ⟨contained _ (tuple i).property he, excluded⟩ i he
      · intro h e he i present
        exact he.2 (h i present)
    have cardAllowed : allowed.card = (F.filter (fun M => M ⊆ Y)).card := by
      apply Finset.card_bij (fun M _ => M.val)
      · intro M hM
        exact Finset.mem_filter.mpr ⟨M.property, (Finset.mem_filter.mp hM).2⟩
      · intro M _ N _ eq
        exact Subtype.ext eq
      · intro M hM
        obtain ⟨inFamily, subset⟩ := Finset.mem_filter.mp hM
        exact ⟨⟨M, inFamily⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, subset⟩, rfl⟩
    rw [tuples, Fintype.card_piFinset_const, cardAllowed, Nat.cast_pow]

theorem local_count_criterion {n : ℕ} (I : Instance n) (k : ℕ) :
    0 < localCount I k ↔ ∃ tuple : Fin k → masks I,
      ∀ e ∈ incomingRetic I, ∃ i, e ∈ (tuple i).val := by
  classical
  have contained : ∀ M ∈ masks I, M ⊆ incomingRetic I := by
    intro M hM
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hM
    intro e he
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp he).1).2
  unfold localCount
  rw [mask_covers_exact _ _ _ contained]
  exact_mod_cast (Finset.card_pos.trans (by simp [Finset.Nonempty]))

theorem embedding_incoming_unique {n : ℕ} {I : Instance n} {S : Finset (Arc n)}
    (hS : Embedding I S) {v x y : Fin n} (vMem : v ∈ I.vertices)
    (hx : (x, v) ∈ S) (hy : (y, v) ∈ S) : x = y := by
  have hx' : (x, v) ∈ S.filter (fun e => e.2 = v) := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hy' : (y, v) ∈ S.filter (fun e => e.2 = v) := Finset.mem_filter.mpr ⟨hy, rfl⟩
  exact congrArg Prod.fst (Finset.card_le_one.mp (hS.2.1 v vMem) _ hx' _ hy')

theorem cover_needs_two_at_reticulation {n : ℕ} {I : Instance n} {k : ℕ}
    (h : Cover I k) {v x y : Fin n} (vMem : v ∈ I.vertices)
    (hx : (x,v) ∈ I.edges) (hy : (y,v) ∈ I.edges) (different : x ≠ y) : 2 ≤ k := by
  obtain ⟨positive, tuple, legal, covers⟩ := h
  obtain ⟨i, hi⟩ := covers _ hx
  obtain ⟨j, hj⟩ := covers _ hy
  have diff : i ≠ j := by
    rintro rfl
    exact different (embedding_incoming_unique (legal i) vMem hi hj)
  have valNe : i.val ≠ j.val := fun eq => diff (Fin.ext eq)
  omega

end TreeCover
