module

public import LevelOneTriples.Witness
public import LevelOneTriples.Reductions

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset


lemma satisfying_network (n : ℕ) (clauses : List Clause) (h : Valid n clauses)
    (hs : Satisfiable clauses) :
    ∃ G, Binary G (levelOneInstance n clauses).taxa ∧ Normal G ∧ OneReticulation G ∧
      Agrees G (levelOneInstance n clauses) := by
  obtain ⟨m,hm⟩ := (encode_equivalence n clauses h).mp hs
  obtain ⟨G,hb,hn,hr,h₁,h₂,h₃,hord⟩ := network_witness _ _ (encode_auxiliary h hm)
  rw [level_taxa]
  exact ⟨G,hb,hn,hr,ordered_level n clauses h G m hm h₁ h₂ h₃ hord⟩

/-- `thm:hard` -/
theorem normal_one_reticulation_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, Binary G (levelOneInstance n clauses).taxa ∧ Normal G ∧ OneReticulation G ∧
        Agrees G (levelOneInstance n clauses) := by
  refine ⟨satisfying_network n clauses h,?_⟩
  rintro ⟨G,hb,_,hr,ha⟩
  exact cactus_reverse n clauses h G hb.1.1 (one_reticulation_level_one _ _ hb.1 hr)
    ⟨ha.1,fun _ hq => ha.2 _ (reduced_sub _ _ hq)⟩

/-- `thm:hard` -/
theorem level_one_reduction_correct (n : Nat) (clauses : List Clause)
    (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, SemiBinary G (levelOneInstance n clauses).taxa ∧ LevelOne G ∧
        Agrees G (levelOneInstance n clauses) := by
  constructor
  · intro hs
    obtain ⟨G,hb,_,hr,ha⟩ := satisfying_network n clauses h hs
    exact ⟨G,hb.1,one_reticulation_level_one _ _ hb.1 hr,ha⟩
  rintro ⟨G,hb,hl,ha⟩
  exact cactus_reverse n clauses h G hb.1 hl ⟨ha.1,fun _ hq => ha.2 _ (reduced_sub _ _ hq)⟩

/-- `thm:degree` -/
theorem bounded_tree_reduction_correct (degree n : Nat) (clauses : List Clause)
    (hd : 2 ≤ degree) (h : Valid n clauses) :
    Satisfiable clauses ↔
      ∃ G, DegreeBoundedTree G (treeInstance degree n clauses).taxa degree ∧
        Agrees G (treeInstance degree n clauses) := by
  constructor
  · intro hs
    obtain ⟨m,hm⟩ := (encode_equivalence n clauses h).mp hs
    obtain ⟨G,hg,h₁,h₂,hord⟩ := tree_witness degree hd _ _ (encode_auxiliary h hm)
    rw [tree_taxa]
    exact ⟨G,hg,(tree_agree G degree n clauses).mpr
      ⟨h₁,h₂,ordered_forbiddens G n clauses h m hm hord⟩⟩
  rintro ⟨G,hg,ha⟩
  exact tree_reverse degree n clauses hd h G hg ha

/-- `thm:hard` -/
theorem reduced_cactus_correct (n : ℕ) (clauses : List Clause) (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Rooted G (ReducedInstance n clauses).taxa ∧
      LevelOne G ∧ Agrees G (ReducedInstance n clauses) := by
  constructor
  · intro hs
    obtain ⟨G,hb,hl,ha⟩ := (level_one_reduction_correct n clauses h).mp hs
    exact ⟨G,hb.1,hl,ha.1,fun _ hq => ha.2 _ (reduced_sub _ _ hq)⟩
  rintro ⟨G,hg,hl,ha⟩
  exact cactus_reverse n clauses h _ hg hl ha

/-- `thm:hard` -/
theorem reduced_normal_correct (n : ℕ) (clauses : List Clause) (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Binary G (ReducedInstance n clauses).taxa ∧
      Normal G ∧ OneReticulation G ∧ Agrees G (ReducedInstance n clauses) := by
  constructor
  · intro hs
    obtain ⟨G,hb,hn,hr,ha⟩ := satisfying_network n clauses h hs
    exact ⟨G,hb,hn,hr,ha.1,fun _ hq => ha.2 _ (reduced_sub _ _ hq)⟩
  rintro ⟨G,hb,hn,hr,ha⟩
  exact (reduced_cactus_correct n clauses h).mpr
    ⟨G,hb.1.1,one_reticulation_level_one _ _ hb.1 hr,ha⟩

end LevelOneTriples
