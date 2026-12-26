module
public import TrinetOrder.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TrinetOrder
open Finset
open scoped Classical

variable {B V : Type*} [LinearOrder B] {F : Formula B V} {d : Layout B}

theorem apart (p q : Slot B) (h : p ≠ q) : edge p q ∨ edge q p := by
  rcases lt_trichotomy p.1 q.1 with a|a|a
  · exact .inl (.inl a)
  · have aux : ∀ x y : Fin 3, x ≠ y → x + 1 = y ∨ y + 1 = x := by decide
    rcases aux p.2 q.2 (fun e => h (Prod.ext a e)) with e|e
    · exact .inl (.inr ⟨a,e⟩)
    · exact .inr (.inr ⟨a.symm,e⟩)
  · exact .inr (.inl a)

theorem layers (h : Fits F d) (p q : Slot B) : d.layer p = d.layer q := by
  have flat (b : B) (i j : Fin 3) : d.layer (b,i) = d.layer (b,j) := by
    have t (k : Fin 3) := (h.tree (b,k) (b,k+1) (.inr ⟨rfl,rfl⟩)).1
    have e := t 0
    have f : d.layer (b,1) ≤ d.layer (b,2) := t 1
    have g : d.layer (b,2) ≤ d.layer (b,0) := t 2
    have a : d.layer (b,0) = d.layer (b,1) := le_antisymm e (f.trans g)
    have c : d.layer (b,1) = d.layer (b,2) := le_antisymm f (g.trans e)
    fin_cases i <;> fin_cases j <;> first | rfl | exact a | exact a.symm | exact c | exact c.symm | exact a.trans c | exact (a.trans c).symm
  have anchor (r : Slot B) : d.layer r = d.layer (F.base F.zero) := by
    obtain ⟨j,hj⟩ := F.seed (F.var r)
    rw [(h.link r).1]
    exact (flat (F.base (F.var r)).1 (F.base (F.var r)).2 j).trans
      ((h.link _).1.trans (congrArg (fun v => d.layer (F.base v)) hj))
  exact (anchor p).trans (anchor q).symm

theorem extractModel (h : Fits F d) : models F (fun v => d.side (F.base v)) := by
  refine ⟨h.orient, fun b hb => ?_⟩
  have lit (r : Slot B) :
      readLit F (fun v => d.side (F.base v)) r = d.side r := (h.link r).2.symm
  rw [lit, lit, lit] at hb
  have step (p q : Slot B) (e : edge p q) (a : d.side p = d.side q) :
      d.top p < d.top q := (h.pair p).trans ((h.tree p q e).2 (layers h _ _) a)
  have i := step (b,0) (b,1) (.inr ⟨rfl,rfl⟩) hb.1
  have j := step (b,1) (b,2) (.inr ⟨rfl,rfl⟩) hb.2
  exact (lt_irrefl _) ((i.trans j).trans (step (b,2) (b,0) (.inr ⟨rfl,rfl⟩)
    (hb.1.trans hb.2).symm))

theorem distinct (h : Fits F d) : separated d := by
  refine ⟨layers h, fun p q ne eq => ?_⟩
  rcases apart p q ne with e|e
  · exact .inl ((h.tree p q e).2 (layers h _ _) eq)
  · exact .inr ((h.tree q p e).2 (layers h _ _) eq.symm)

theorem rigid (h : Fits F d) :
    view d = (d.side, directed d.side) := by
  refine Prod.ext rfl (funext fun p => funext fun q => propext ?_)
  change (d.side p = d.side q ∧ d.bot p < d.top q) ↔ directed d.side p q
  constructor
  · rintro ⟨eq,lt⟩
    refine ⟨eq,?_⟩
    have ne : p ≠ q := by rintro rfl; exact (h.pair p).not_ge lt.le
    rcases apart p q ne with e|e
    · exact e
    · have j := (h.tree q p e).2 (layers h _ _) eq.symm
      exact False.elim ((h.pair p).not_ge ((lt.trans (h.pair q)).trans j).le)
  · rintro ⟨eq,e⟩
    exact ⟨eq,(h.tree p q e).2 (layers h _ _) eq⟩

end TrinetOrder
