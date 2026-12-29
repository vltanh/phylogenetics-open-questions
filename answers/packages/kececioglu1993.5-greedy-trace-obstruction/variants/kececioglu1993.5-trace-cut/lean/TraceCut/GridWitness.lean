module

public import TraceCut.GridFrontier

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

open Relation

variable {n t : ℕ} {u v : Cell n} {ext : Bool}

theorem schedule_front (u : Cell n) :
    GridFront (gridSchedule n) (gridSchedule n u) u :=
  ⟨le_rfl,fun v e => (schedule_scores n 0 0).1 v u e⟩

theorem closed_after (h : n ≤ t) (l : t ≤ gridSchedule n u)
    (r : t ≤ gridSchedule n v) (e : gridAdj u v) :
    gridSchedule n u = gridSchedule n v := by
  cases u <;> cases v <;> simp [gridAdj] at e
  all_goals simp only [gridSchedule] at l r ⊢
  all_goals omega

theorem member_after (h : n ≤ t)
    (e : GridMember ext (gridSchedule n) t u v) :
    GridFront (gridSchedule n) t v := by
  rcases e with g|⟨_,l,z,g,p⟩
  · exact g.2.1
  have eq := closed_after h g.2.1.1 l p
  suffices e : gridSchedule n z = t by
    rw [← e,eq]
    exact schedule_front v
  have pz := g.2.1
  cases z
  · exact False.elim (Nat.not_le_of_lt (Fin.isLt _) (le_trans h pz.1))
  · exact le_antisymm h pz.1
  · rename_i i
    exact le_antisymm (pz.2 (.h i) rfl) pz.1
  · exact le_antisymm h pz.1
  · rename_i i
    exact le_antisymm (pz.2 (.y i) rfl) pz.1
  · cases v <;> simp [gridAdj] at p
    simp only [gridSchedule] at l
    omega
  · exact le_antisymm h pz.1
  exact le_antisymm (pz.2 .c trivial) pz.1

theorem schedule_no_arc (h : n ≤ t) :
    ¬ GridArc ext (gridSchedule n) t u v := by
  rintro ⟨x,y,l,r,e⟩
  exact (not_lt_of_ge (member_after h l).1) ((member_after h r).2 _ e)

theorem grid_symmetric {n : ℕ} (u v : Cell n) (e : gridAdj u v) : gridAdj v u := by
  cases u <;> cases v <;> simp [gridAdj] at e ⊢

theorem component_reverse {T : Ranks n} (e : GridComp T t u v) :
    GridComp T t v u := by
  refine ⟨e.2.1,e.1,?_⟩
  have g := e.2.2
  clear e
  induction g with
  | refl => exact .refl
  | tail _ f ih =>
    exact .head ⟨f.2.1,f.1,grid_symmetric _ _ f.2.2⟩ ih

theorem schedule_symmetric (h : n ≤ t)
    (e : GridReach ext (gridSchedule n) t u v) :
    GridReach ext (gridSchedule n) t v u := by
  induction e with
  | refl => exact .refl
  | tail _ f ih =>
    rcases f with f|f
    · exact .head (.inl (component_reverse f)) ih
    exact False.elim (schedule_no_arc h f)

theorem schedule_incoming (i : Fin n)
    (e : GridReach ext (gridSchedule n) i.val u (.a i)) : u = .a i := by
  apply lead_unreachable ext _ i u e
  intro z k
  cases z <;> simp [Guard,startCell,turnCell,gridSchedule] at k ⊢ <;> omega

theorem schedule_source (ext : Bool) (u : Cell n) :
    GridSource ext (gridSchedule n) (gridSchedule n u) u := by
  refine ⟨schedule_front _,?_⟩
  intro v p
  by_cases k : n ≤ gridSchedule n u
  · exact schedule_symmetric k p
  cases u <;> simp [gridSchedule] at k
  case b => omega
  rename_i i
  rw [schedule_incoming i p]
  exact .refl

def central {n : ℕ} : Cell n → Cell n
  | .a i => .a i
  | .b i => .b i
  | .h _ | .y _ | .c => .c
  | .x _ | .j _ | .d => .d

theorem schedule_middle (e : gridSchedule n v = gridSchedule n u) :
    GridComp (gridSchedule n) (gridSchedule n u) u v := by
  have h (x : Cell n) :
      GridComp (gridSchedule n) (gridSchedule n x) x (central x) := by
    have f := schedule_front x
    have g : GridFront (gridSchedule n) (gridSchedule n x) (central x) := by
      convert schedule_front (central x) using 1
      cases x <;> rfl
    cases x
    · exact GridComp.same f
    · exact GridComp.link f g trivial
    · exact GridComp.link f g trivial
    · exact GridComp.link f g trivial
    · exact GridComp.link f g trivial
    · exact GridComp.same f
    · exact GridComp.same f
    exact GridComp.same f
  have eq : central v = central u := by
    cases v <;> cases u <;> simp [gridSchedule,central] at e ⊢ <;> omega
  have g := component_reverse (h v)
  rw [e,eq] at g
  exact ⟨(h u).1,g.2.1,(h u).2.2.trans g.2.2⟩

theorem grid_attain (n : ℕ) (ext : Bool) : GridCertificate ext (gridSchedule n) := by
  refine ⟨⟨(schedule_scores n 0 0).1,schedule_source ext⟩,
    fun _ _ e => schedule_middle e,?_⟩
  intro u
  by_cases k : n ≤ gridSchedule n u
  · exact .inl fun _ l e => (closed_after k le_rfl l e).symm
  cases u <;> simp [gridSchedule] at k
  case b => omega
  exact .inr fun _ e => schedule_incoming _ e

theorem grid_cost (n p w : ℕ) (ext : Bool) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridSourced ext T ∧ gridScore p w T = r} (4*n*w) ∧
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridCertificate ext T ∧ gridScore p w T = r}
      (4*n*w) := by
  have g := grid_attain n ext
  have e := (schedule_scores n p w).2
  constructor
  · refine ⟨⟨_,g.1,e⟩,?_⟩
    rintro _ ⟨T,f,rfl⟩
    exact forced_score ext p w T f
  refine ⟨⟨_,g,e⟩,?_⟩
  rintro _ ⟨T,f,rfl⟩
  exact forced_score ext p w T f.1

end

end TraceCut
