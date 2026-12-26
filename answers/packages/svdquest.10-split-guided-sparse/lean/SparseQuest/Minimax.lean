module
public import SparseQuest.Design

@[expose] public noncomputable section
namespace SparseQuest
open Finset

variable {H Q B : Type*}

private lemma guessed (label : H → Q → B) (S : Finset H) (d : ℕ)
    (ne : S.Nonempty) (small : S.card ≤ 1) : Solvable label S d := by
  obtain ⟨g, hg⟩ := ne
  refine ⟨.guess g, ?_, fun h hh => ?_⟩
  · cases d <;> simp [Plan.budget]
  · exact card_le_one.mp small _ hg _ hh

theorem depthZero {H Q B : Type*} (label : H → Q → B) (S : Finset H) (ne : S.Nonempty) :
    Solvable label S 0 ↔ S.card ≤ 1 := by
  refine ⟨?_, guessed label S 0 ne⟩
  rintro ⟨p, budget, right⟩
  cases p with
  | guess g =>
    simp only [Plan.correct] at right
    exact card_le_one.mpr (fun x hx y hy => (right x hx).symm.trans (right y hy))
  | ask q child => simp [Plan.budget] at budget

theorem minimaxStep {H Q B : Type*} [DecidableEq B] (label : H → Q → B) (S : Finset H)
    (ne : S.Nonempty) (d : ℕ) :
    Solvable label S (d + 1) ↔ S.card ≤ 1 ∨
      ∃ q : Q, ∀ b : B, (cell label S q b).Nonempty → Solvable label (cell label S q b) d := by
  constructor
  · rintro ⟨p, budget, right⟩
    cases p with
    | guess g =>
      simp only [Plan.correct] at right
      exact Or.inl (card_le_one.mpr (fun x hx y hy => (right x hx).symm.trans (right y hy)))
    | ask q child =>
      simp only [Plan.budget] at budget
      refine Or.inr ⟨q, fun b _ => ⟨child b, budget b, ?_⟩⟩
      intro h hh
      obtain ⟨hs, hb⟩ := mem_filter.mp hh
      specialize right h hs
      rw [Plan.correct, hb] at right
      exact right
  · rintro (small | ⟨q, solve⟩)
    · exact guessed label S _ ne small
    have total (b : B) : Solvable label (cell label S q b) d := by
      by_cases live : (cell label S q b).Nonempty
      · exact solve b live
      obtain ⟨g, _⟩ := ne
      refine ⟨.guess g, ?_, fun h hh => False.elim (live ⟨h, hh⟩)⟩
      cases d <;> simp [Plan.budget]
    unfold Solvable at total
    choose child good using total
    refine ⟨.ask q child, by simpa only [Plan.budget] using fun b => (good b).1, ?_⟩
    intro h hh
    rw [Plan.correct]
    exact (good _).2 h (mem_filter.mpr ⟨hh, rfl⟩)

theorem informativeRoot {H Q B : Type*} [DecidableEq B] (label : H → Q → B) (S : Finset H)
    (ne : S.Nonempty) (d : ℕ) (depth : Solvable label S (d + 1))
    (least : ¬ Solvable label S d) :
    ∃ q : Q, ∀ b : B, (cell label S q b).Nonempty →
      (cell label S q b).card < S.card ∧ Solvable label (cell label S q b) d := by
  obtain small | ⟨q, split⟩ := (minimaxStep label S ne d).mp depth
  · exact False.elim (least (guessed label S _ ne small))
  refine ⟨q, fun b h => ⟨?_, split b h⟩⟩
  by_contra! large
  have eq : cell label S q b = S := eq_of_subset_of_card_le (filter_subset _ _) large
  exact least (eq ▸ split b h)

end SparseQuest
