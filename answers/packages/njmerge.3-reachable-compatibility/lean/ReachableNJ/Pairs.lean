module

public import ReachableNJ.Update

public section

namespace ReachableNJ

open Finset

variable {α : Type*} [DecidableEq α]

private lemma side_inside (t : ReachableNJ.Tree α) (q : Quartet α) (hd : t.Displays q) :
    ∃ b, Quartet.side q b ⊆ t.leaves := by
  rcases displayed_side t q hd with h | h
  · exact ⟨false, by simpa [Quartet.side,insert_subset_iff] using h⟩
  · exact ⟨true, by simpa [Quartet.side,insert_subset_iff] using h⟩

private lemma top_separated (t : ReachableNJ.Tree α) (q r : Quartet α) (hq : Tree.Separates t.leaves q)
    (hr : t.Displays r) : Quartet.SideSeparated q r := by
  obtain ⟨b,hb⟩ := side_inside t r hr
  rcases hq with ⟨_,_,h2,h3⟩ | ⟨_,_,h0,h1⟩
  · exact ⟨true,b,Disjoint.mono_right hb (by simp [Quartet.side,h2,h3])⟩
  · exact ⟨false,b,Disjoint.mono_right hb (by simp [Quartet.side,h0,h1])⟩

private lemma cross_separated (t u : ReachableNJ.Tree α) (q r : Quartet α) (disj : Disjoint t.leaves u.leaves)
    (hq : t.Displays q) (hr : u.Displays r) : Quartet.SideSeparated q r := by
  obtain ⟨a,ha⟩ := side_inside t q hq
  obtain ⟨b,hb⟩ := side_inside u r hr
  exact ⟨a,b,disj.mono ha hb⟩

lemma displayed_separated (t : ReachableNJ.Tree α) (ht : t.WellFormed) (q r : Quartet α)
    (hq : t.Displays q) (hr : t.Displays r) : Quartet.SideSeparated q r := by
  induction t with
  | leaf x => exact top_separated (.leaf x) _ _ hq hr
  | node l u il iu =>
    rcases hq with hq | hq
    · exact top_separated (.node l u) _ _ hq hr
    rcases hr with hr | hr
    · obtain ⟨a,b,h⟩ := top_separated (.node l u) r q hr (Or.inr hq)
      exact ⟨b,a,h.symm⟩
    rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact il ht.1 hq hr
    · exact cross_separated l u q r ht.2.2 hq hr
    · exact cross_separated u l q r ht.2.2.symm hq hr
    · exact iu ht.2.1 hq hr

theorem pairwise_tree_iff (q r : Quartet α) (hq : Quartet.Good q) (hr : Quartet.Good r) :
    Quartet.SideSeparated q r ↔
      ∃ t : ReachableNJ.Tree α, t.WellFormed ∧ t.leaves = Quartet.taxa q ∪ Quartet.taxa r ∧
        t.Displays q ∧ t.Displays r := by
  refine ⟨Tree.pairwise_tree q r hq hr, ?_⟩
  rintro ⟨t,ht,_,dq,dr⟩
  exact displayed_separated t ht q r dq dr

private lemma blocked_obstruction (x y : Fin 5) (hne : x ≠ y)
    (all : ∀ i, Apart (Quartet.map (identify x y) (obstruction i)))
    (pairs : ∀ i j, Quartet.SideSeparated (Quartet.map (identify x y) (obstruction i))
      (Quartet.map (identify x y) (obstruction j))) : False := by
  revert x y
  unfold Apart Quartet.SideSeparated
  decide

/-- The obstruction has a displaying tree for each pair but none for the full profile. -/
theorem obstruction_incompatible :
    (∀ i, Quartet.Good (obstruction i)) ∧
    (∀ i j, Quartet.SideSeparated (obstruction i) (obstruction j)) ∧
    ¬ Compatible obstruction := by
  have good : ∀ i, Quartet.Good (obstruction i) := by
    unfold Quartet.Good Function.Injective
    decide
  refine ⟨good, by unfold Quartet.SideSeparated; decide, ?_⟩
  intro compatible
  have mem (i j) : obstruction i j ∈ profileTaxa obstruction :=
    mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩
  obtain ⟨x,_,y,_,hne,t,ht,_,hd⟩ := exact_progress obstruction _ good mem
    (by decide) ((compatible_feasible _).mp compatible)
  exact blocked_obstruction x y hne (fun i => display_apart t _ (hd i))
    (fun i j => displayed_separated t ht _ _ (hd i) (hd j))

end ReachableNJ
