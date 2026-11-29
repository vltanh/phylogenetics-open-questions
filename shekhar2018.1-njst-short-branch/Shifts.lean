module
public import NJst
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst
open Finset Cslib.Bioinformatics.Phylogenetics.NeighborJoining

/-- Suppressing a degree-two gene root gives an unrooted tree. In that tree
the number of internal vertices on a path equals its edge count minus one. -/
def internodes {X : Type*} [DecidableEq X] (d : X→X→ℝ) (x y : X) := if x=y then d x y else d x y-1

/-- Transfer each completed or intermediate NJ trace between the two path
counting conventions. The surviving cluster sets and all chosen joins agree. -/
theorem shift_run {X : Type*} [Fintype X] [DecidableEq X] {d d' : X→X→ℝ} (c : ℝ)
    (diag : ∀x, d' x x=d x x) (off : ∀x y, x≠y → d' x y=d x y+c+c)
    {S D C} (run : NJRun d S D C) :
    ∃ D', NJRun d' S D' C ∧ ∃ z : Finset X→ℝ,
    (∀u∈S, D' u u=D u u) ∧ (∀u∈S,∀v∈S,u≠v → D' u v=D u v+z u+z v) := by
  induction run with
  | init =>
    refine ⟨_,.init,fun _ => c,?_,?_⟩
    · intro u hu; obtain ⟨x,_,rfl⟩ := mem_image.mp hu; simpa [initialDist] using diag x
    · intro u hu v hv ne
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu; obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      simpa [initialDist] using off x y (by simpa using ne)
  | @join S D C a b run size ha hb ab best ih =>
    obtain ⟨D',run',z,hdiag,hoff⟩ := ih
    have choose (i) (hi : i∈S) (j) (hj : j∈S) (ij : i≠j) :
        qCriterion S D' a b ≤ qCriterion S D' i j := by
      rw [qCriterion_eq_sub_of_shift S z hdiag hoff ha hb ab,
        qCriterion_eq_sub_of_shift S z hdiag hoff hi hj ij]
      exact sub_le_sub_right (best i hi j hj ij) _
    let u := a∪b
    refine ⟨_,.join run' size ha hb ab choose,fun x => if x=u then 0 else z x,?_,?_⟩
    all_goals
      have old {x : Finset X} (hx : x∈insert (a∪b) ((S.erase a).erase b)) (ne : x≠u) :
          x∈S ∧ x≠a ∧ x≠b := by
        have j := mem_erase.mp ((mem_insert.mp hx).resolve_left ne)
        exact ⟨(mem_erase.mp j.2).2,(mem_erase.mp j.2).1,j.1⟩
    · intro x hx; by_cases e : x=u
      · simp [joinDist,←show u=a∪b from rfl,e]
      · simpa [joinDist,←show u=a∪b from rfl,e] using hdiag x (old hx e).1
    · intro x hx y hy ne
      by_cases ex : x=u <;> by_cases ey : y=u
      · exact (ne (ex.trans ey.symm)).elim
      · have h := old hy ey
        simp only [joinDist,←show u=a∪b from rfl,ex,ite_true,ey,ite_false,add_zero]
        rw [hoff a ha y h.1 h.2.1.symm,hoff b hb y h.1 h.2.2.symm,hoff a ha b hb ab]; ring
      · have h := old hx ex
        simp only [joinDist,←show u=a∪b from rfl,ey,ite_true,ex,ite_false,add_zero]
        rw [hoff a ha x h.1 h.2.1.symm,hoff b hb x h.1 h.2.2.symm,hoff a ha b hb ab]; ring
      · simpa [joinDist,←show u=a∪b from rfl,ex,ey] using hoff x (old hx ex).1 y (old hy ey).1 ne

theorem failure_internodes_iff {X V : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph V)
    (ι : X→V) (d : X→X→ℝ) : failed G ι (internodes d) ↔ failed G ι d := by
  constructor
  · rintro ⟨S,D,C,r,h,j⟩
    obtain ⟨D',r',_⟩ := shift_run (d':=d) (1/2) (by simp [internodes])
      (by intro x y ne; simp [internodes,ne]; ring) r
    exact ⟨S,D',C,r',h,j⟩
  · rintro ⟨S,D,C,r,h,j⟩
    obtain ⟨D',r',_⟩ := shift_run (d':=internodes d) (-1/2) (by simp [internodes])
      (by intro x y ne; simp [internodes,ne]; ring) r
    exact ⟨S,D',C,r',h,j⟩

end NJst
