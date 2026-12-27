module

public import LevelOneCover.Separation

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover

open Network

lemma obstruction {N : Network} (h : LevelOne N) : LongShortcut N → TripleObstruction N := by
  apply level_induction h
  · intro M b a k
    rcases a.cases b with t|⟨r,g⟩
    · exact (no_tree_detour t k).elim
    exact g.triple k
  intro B H l b k _ _ ih im d
  rcases (l.long_iff b.1 k.1).mp d with e|e
  · exact TripleObstruction.above l b.1 k.1 (ih e)
  exact TripleObstruction.below l b.1 k.1 (im e)

lemma construct {N : Network} (h : LevelOne N) : ¬LongShortcut N → UniversalSurvival N := by
  apply level_induction h
  · intro M b a k T d
    rcases a.cases b with t|⟨r,g⟩
    · exact (t.restricts (d.displays t.1)).common
    exact g.short k (d.displays b.1)
  intro B H l b k _ _ ih im n
  rw [l.long_iff b.1 k.1,not_or] at n
  exact UniversalSurvival.compose l b.1 k.1 (ih n.1) (im n.2)

/-- `lem:trees` -/
theorem tree_common_survivor (N T : Network) (htree : N.Tree) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  exact (htree.restricts hdisplay).common

/-- `lem:orchard` -/
theorem level_one_orchard (N : Network) (hlevel : LevelOne N) :
    ∃ S, MinimalReduction N S := by
  obtain ⟨S,m,_⟩ := level_row hlevel
  exact ⟨S,m⟩

/-- `thm:obstruct` -/
theorem long_shortcut_obstructs_triple (N : Network) (hlevel : LevelOne N)
    (hbad : LongShortcut N) :
    ∃ T : Network, N.Displays T ∧ T.leaves.card = 3 ∧ ¬CommonMinimal N T := by
  obtain ⟨T,t,c,f⟩ := obstruction hlevel hbad
  refine ⟨_,t.displays hlevel.1,c,?_⟩
  rintro ⟨S,⟨s,r,q⟩,a⟩
  exact f S ⟨s,a,r⟩ ⟨q,by simp⟩

/-- `thm:short` -/
theorem short_galls_common_survivor (N T : Network) (hlevel : LevelOne N)
    (hgood : ¬LongShortcut N) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  obtain ⟨U,d,e,k⟩ := hdisplay.representative hlevel.1
  exact e.transfer k (construct hlevel hgood _ d)

/-- `thm:main` -/
theorem level_one_finite_cover (N : Network) (hlevel : LevelOne N) :
    (FiniteCover N ↔ ¬LongShortcut N) ∧ (TripleCover N ↔ FiniteCover N) := by
  have pass : ¬LongShortcut N → FiniteCover N := by
    intro g
    refine finite_iff.mpr ?_
    intro T d
    exact (survives_iff hlevel.1 d.1.1 d.2.1).mpr (short_galls_common_survivor N T hlevel g d)
  have all : FiniteCover N → TripleCover N := fun f T d _ => finite_iff.mp f T d
  have fail : TripleCover N → ¬LongShortcut N := by
    intro t z
    obtain ⟨T,d,e,p⟩ := long_shortcut_obstructs_triple N hlevel z
    exact p (t _ d e)
  exact ⟨⟨fun f => fail (all f),pass⟩,fun f => pass (fail f),all⟩

end LevelOneCover
