module

public import LocusQuartets.SpeciesProjection

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded
open scoped NNReal

variable {α : Type*}

/-- Marks present at the top of a population schedule. A sequential
quartet has three at the first meeting and four at the top. -/
def topMarks : Crown → ℕ
  | .triple _ => 3
  | .balanced _ | .sequential .. => 4

theorem marks_le_capacity (s : Schedule) : topMarks s.above ≤ s.capacity.val := by
  obtain ⟨l,r,c,hl,hr⟩ := s
  cases c <;>
    simp only [Schedule.capacity,topMarks,Limb.bound,Crown.incoming] <;>
    simp only [Crown.marks] at hr <;> omega

namespace Cut

def Matches : Cut α → Prop
  | quartet _ s => topMarks s.above = 4
  | _ => True

theorem step_matches (x : Segment) {q : Cut α} (h : q.Matches) : (q.step x).Matches := by
  cases q with
  | quartet A s =>
    change topMarks (addTop x s.above) = 4
    change topMarks s.above = 4 at h
    generalize s.above = c at *
    cases c <;> simp [addTop,topMarks] at *
  | _ => trivial

theorem join_matches {u v : Cut α} (ha : u.Matches) (hb : v.Matches) (A : Finset α) (n : ℕ) :
    (join A n u v).Matches := by
  cases u <;> cases v <;> simp only [join]
  all_goals first | trivial | exact step_matches _ ha | exact step_matches _ hb

theorem finish_marks (q : Cut α) (h : q.arity = 3 ∨ q.arity = 4) (hm : q.Matches) :
    topMarks (q.finish h).2.above = q.arity := by
  cases q <;> simp [arity] at h
  · rfl
  · exact hm

theorem travel_budget (q : Cut α) (x : ℝ≥0) :
    (q.step ⟨0,x⟩).budget = q.budget := by
  cases q <;> simp [step,budget,Schedule.capacity,Limb.bound,arrivals_step,extend,addTop_incoming]

theorem join_complete {u v : Cut α} (A : Finset α) (h : u.arity + v.arity ≤ 4)
    (hp : 1 ≤ u.budget + v.budget) :
    (join A (u.budget + v.budget) u v).budget = u.budget + v.budget := by
  cases u <;> cases v <;>
    simp only [arity,join,step,extend,budget,Schedule.capacity,Limb.bound,arrivals_step,
      addTop_incoming] at *
  all_goals first | omega | (simp only [Crown.incoming,arrivals]; omega)

end Cut

namespace Tree

variable [DecidableEq α] {t : Tree α} {M : Finset α}

theorem project_matches (t : Tree α) (ν : Counts α) (M : Finset α) :
    (t.project ν M).Matches := by
  induction t with
  | leaf a => rw [project]; split <;> trivial
  | fork l e r f ih jh =>
    rw [project]
    exact Cut.join_matches (Cut.step_matches _ ih) (Cut.step_matches _ jh) _ _

theorem top_count (hv : t.Valid) (hm : t.count M = 3 ∨ t.count M = 4) (ν : Counts α) :
    topMarks (restrict ν hv hm).2.above = t.count M := by
  unfold restrict
  rw [Cut.finish_marks _ _ (project_matches _ _ _),project_arity ν hv (by omega)]

theorem separate_budget (hv : t.Valid) (hm : t.count M ≤ 4) :
    (t.project (.separate α) M).budget = t.tips.card := by
  induction t with
  | leaf a => rw [project]; split <;> simp [Cut.budget,tips]
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at hm
    have h₁ := project_arity (M := M) (.separate α) hl (by omega)
    have h₂ := project_arity (M := M) (.separate α) hr (by omega)
    specialize ih hl (by omega)
    specialize jh hr (by omega)
    have hz : 1 ≤ l.tips.card + r.tips.card :=
      (Finset.card_pos.mpr l.tips_nonempty).trans_le (Nat.le_add_right _ _)
    have h := Cut.join_complete
      (u := (l.project (.separate α) M).step ⟨0,e.units⟩)
      (v := (r.project (.separate α) M).step ⟨0,f.units⟩)
      ((fork l e r f).marks M)
      (by simpa only [Cut.step_arity,h₁,h₂] using hm)
      (by simpa only [Cut.travel_budget,ih,jh] using hz)
    rw [project,card_fork hd]
    simp only [Cut.travel_budget,ih,jh] at h
    simpa only [Counts.separate,card_fork hd] using h

/-- The count budget is exact when no arrivals have coalesced below
the marked subtree. -/
theorem full_capacity (hv : t.Valid) (hm : t.count M = 3 ∨ t.count M = 4) :
    (restrict (.separate α) hv hm).2.capacity.val = t.tips.card :=
  (Cut.finish_spec _ _).2.2.trans (separate_budget hv (by omega))

end Tree
end LocusQuartets.Species
