module
public import FreeEndpoints.Reduction
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FreeEndpoints
open Finset
open scoped Classical

variable {r : ℕ}

theorem leastTest {s : Set Cost} {b : Cost} (h : least s b) (z : Cost) :
    z ≤ b ↔ ∀ y ∈ s, z ≤ y := by
  constructor
  · intro l y hy
    exact l.trans (h.2 (Set.mem_insert_of_mem _ hy))
  · intro l
    rcases Set.mem_insert_iff.mp h.1 with eq|mem
    · exact eq.symm ▸ le_top
    · exact l b mem

theorem groups_fast (m : Model r) (v : Tables r) (hv : recurrences (muted m) v)
    (i j : Positions r) (box : arcBox m i j) :
    v.G2 i j = appendLast m v i j := by
  have gap (p w : Positions r)
      (ok : ∀ t, i t < p t ∧ p t < w t ∧ w t < j t) :
      validBox m (shiftUp p) (shiftDown w) := by
    intro t
    have h := ok t
    have g : j t ≤ m.length t := (box t).2.2
    unfold shiftUp shiftDown
    omega
  apply eq_of_forall_le_iff
  intro z
  rw [leastTest (hv.2.2.2.2.1 i j box),appendLast,Finset.le_inf_iff]
  simp only [between,Fintype.mem_piFinset,mem_Ioo,bridge,inf_add_test]
  constructor
  · intro h w hw p hp
    have ok (t) := And.intro (hp t).1 (And.intro (hp t).2 (hw t).2)
    have le := h _ ⟨p,w,ok,rfl⟩
    rw [quiet m v hv _ _ (gap p w ok),add_zero] at le
    exact le
  · rintro h _ ⟨p,w,ok,rfl⟩
    rw [quiet m v hv _ _ (gap p w ok),add_zero]
    exact h w (fun t => ⟨(ok t).1.trans (ok t).2.1,(ok t).2.2⟩)
      p (fun t => ⟨(ok t).1,(ok t).2.1⟩)

theorem folds_fast (m : Model r) (v : Tables r) (hv : recurrences (muted m) v)
    (a b : Positions r) (box : arcBox m a b)
    (ts : List (Fin r)) (unique : ts.Nodup) (full : ∀ t, t ∈ ts) :
    v.F a b = min (∑ t, v.hairpin t ⟨a t,b t⟩) (contract v ts (boxOf a b)) := by
  have gap (p w : Positions r)
      (ok : ∀ t, a t ≤ p t ∧ p t < w t ∧ w t ≤ b t) :
      v.D (shiftUp p) (shiftDown w) = 0 := by
    apply quiet m v hv
    intro t
    have h := ok t
    have g : b t ≤ m.length t := (box t).2.2
    unfold shiftUp shiftDown
    omega
  have zero (p : Positions r) : anchorValue (muted m) p = 0 := by
    simp [anchorValue,columnValue,muted]
  apply eq_of_forall_le_iff
  intro z
  have all : ts.toFinset = univ := by ext t; simp [full]
  have test := contraction v ts unique (boxOf a b) z 0
  simp only [full, forall_const, not_true_eq_false, IsEmpty.forall_iff, all, add_zero,
    boxOf] at test
  rw [leastTest (hv.2.2.2.2.2.2.1 a b box),le_min_iff,test]
  have left (i j : Positions r) (h : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t) :=
    gap a i (fun t => ⟨le_rfl,(h t).1,((h t).2.1.trans (h t).2.2).le⟩)
  have right (i j : Positions r) (h : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t) :=
    gap j b (fun t => ⟨((h t).1.trans (h t).2.1).le,(h t).2.2,le_rfl⟩)
  unfold foldChoices
  rw [Set.forall_mem_insert,zero,zero,gap a b (fun t => ⟨le_rfl,(box t).2.1,le_rfl⟩),
    zero_add,zero_add,add_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    let i := fun t => (y t).left
    let j := fun t => (y t).right
    have ok : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t := hy
    have l := h _ ⟨i,j,ok,rfl⟩
    rw [left i j ok,right i j ok,add_zero,add_zero,zero_add] at l
    exact l
  · rintro h _ ⟨i,j,ok,rfl⟩
    rw [left i j ok,right i j ok,add_zero,add_zero,zero_add]
    exact h (boxOf i j) ok

end FreeEndpoints
