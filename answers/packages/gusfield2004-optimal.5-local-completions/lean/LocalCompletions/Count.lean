module

public import LocalCompletions.Pull

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable [LinearOrder C] [LinearOrder D]

def First (X : Complete R C) (i : C) : Prop :=
  NontrivialAt X i ∧ ∀ j, Linked X i j → i ≤ j

theorem first_eq {X : Complete R C} {i j : C} (hi : First X i) (hj : First X j)
    (l : Linked X i j) : i = j :=
  le_antisymm (hi.2 _ l) (hj.2 _ (reverseLink l))

variable [Fintype C] [Fintype D]

theorem first_card (X : Complete R C) [Fintype {i // First X i}] :
    gallCount X = Fintype.card {i // First X i} := by
  classical
  rw [Fintype.card_subtype]
  unfold gallCount First
  congr

theorem lead {X : Complete R C} {i : C} (ha : NontrivialAt X i) :
    ∃ j : {j // First X j}, Linked X i j.1 := by
  classical
  let s := Finset.univ.filter (Linked X i)
  have mem (c : C) : c ∈ s ↔ Linked X i c := by simp [s]
  have hn : s.Nonempty := ⟨i, (mem i).mpr .refl⟩
  let j := s.min' hn
  have lj : Linked X i j := (mem j).mp (s.min'_mem _)
  have hj : NontrivialAt X j := by
    rcases (reverseLink lj).cases_head with e | ⟨c, hc, _⟩
    · exact e.symm ▸ ha
    · exact ⟨c,hc⟩
  exact ⟨⟨j, hj, fun d ld => s.min'_le d ((mem d).mpr (lj.trans ld))⟩, lj⟩

theorem pull_count {X : Complete R C} (h : SongGood X) (f : T → R) (g : D → C) :
    gallCount (pull X f g) ≤ gallCount X := by
  classical
  rw [first_card, first_card]
  have hmap (i : {i // First (pull X f g) i}) :
      ∃ j : {j // First X j}, Linked X (g i.1) j.1 := lead (image_active i.2.1)
  choose m hm using hmap
  refine Fintype.card_le_of_injective m (fun i j e => Subtype.ext ?_)
  have path := hm i
  rw [e] at path
  exact first_eq i.2 j.2 (survives h i.2.1 j.2.1 (path.trans (reverseLink (hm j))))

theorem projection_bound {X : Complete R C} (h : SongGood X) (f : T → R)
    (g : D → C) (hg : Monotone g) :
    SongGood (pull X f g) ∧ gallCount (pull X f g) ≤ gallCount X :=
  ⟨pull_good h f g hg, pull_count h f g⟩

end LocalCompletions
