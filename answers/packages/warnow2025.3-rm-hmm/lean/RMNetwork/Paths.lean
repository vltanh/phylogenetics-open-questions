module
public import RMNetwork.Distance
public import RMNetwork.Shape
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

variable {P Q : V → V}

lemma Sound.high (h : A.Sound) (p : A.Pick P) (hu : A.live u) (hv : A.live v)
    (ne : u ≠ v) (le : A.rank v ≤ A.rank u) : A.edge (P u) u := by
  apply p u hu
  rintro rfl
  exact (h.before hv (Ne.symm ne)).not_ge le

lemma right_step (h : A.Sound) (p : A.Pick P) (hu : A.live u) (hv : A.live v)
    (ne : u ≠ v) (le : A.rank u ≤ A.rank v) :
    A.dist P u v = A.dist P u (P v) + 1 := by
  have ev := h.high p hv hu (Ne.symm ne) le
  rcases le.eq_or_lt with e|lt
  · have eu := h.high p hu hv ne e.ge
    have t : A.rank (P u) < A.rank v := (h.order eu).trans_eq e
    have s : A.rank (P v) < A.rank u := (h.order ev).trans_eq e.symm
    rw [down_left h eu ne e.ge, down_right h ev (fun eq => t.ne (congrArg A.rank eq)) t,
      down_left h eu (fun eq => s.ne' (congrArg A.rank eq)) s.le]
  · exact down_right h ev ne lt

lemma symm (h : A.Sound) (p : A.Pick P) {u v : V} (hu : A.live u) (hv : A.live v) :
    A.dist P u v = A.dist P v u := by
  by_cases ne : u = v
  · rw [ne]
  rcases le_total (A.rank v) (A.rank u) with le|le
  · have e := h.high p hu hv ne le
    rw [down_left h e ne le, right_step h p hv hu (Ne.symm ne) le, symm h p (h.closed e).1 hv]
  · have e := h.high p hv hu (Ne.symm ne) le
    rw [down_left h e (Ne.symm ne) le, right_step h p hu hv ne le, symm h p hu (h.closed e).1]
termination_by A.rank u + A.rank v
decreasing_by all_goals have := h.order e; omega

lemma zero_iff (h : A.Sound) (p : A.Pick P) (hu : A.live u) (hv : A.live v) :
    A.dist P u v = 0 ↔ u = v := by
  refine ⟨fun e => ?_, fun e => e ▸ self _ _ _⟩
  by_contra ne
  rcases le_total (A.rank v) (A.rank u) with le|le
  · rw [down_left h (h.high p hu hv ne le) ne le] at e; contradiction
  · rw [right_step h p hu hv ne le] at e; contradiction

lemma one_iff (h : A.Sound) (p : A.Pick P) (hu : A.live u) (hv : A.live v) :
    A.dist P u v = 1 ↔ (A.edge u v ∧ P v = u) ∨ (A.edge v u ∧ P u = v) := by
  constructor
  · intro d
    have ne : u ≠ v := by rintro rfl; rw [self] at d; contradiction
    rcases le_total (A.rank v) (A.rank u) with le|le
    · have e := h.high p hu hv ne le
      rw [down_left h e ne le, Nat.succ_inj, zero_iff h p (h.closed e).1 hv] at d
      exact Or.inr ⟨d ▸ e,d⟩
    · have e := h.high p hv hu (Ne.symm ne) le
      rw [right_step h p hu hv ne le, Nat.succ_inj, zero_iff h p hu (h.closed e).1] at d
      exact Or.inl ⟨d.symm ▸ e,d.symm⟩
  · rintro (⟨e,eq⟩|⟨e,eq⟩)
    · rw [right_step h p hu hv (h.ne e) (h.order e).le, eq, self]
    · have a : A.edge (P u) u := by rwa [eq]
      rw [down_left h a (h.ne e).symm (h.order e).le, eq, self]

lemma peel (h : A.Sound) (p : A.Pick P) (hu : A.live u) {v : V} (hv : A.live v)
    (unrelated : ¬Relation.ReflTransGen A.edge u v) :
    A.dist P u v = A.dist P (P u) v + 1 := by
  have ne : u ≠ v := by rintro rfl; exact unrelated .refl
  have eu : A.edge (P u) u := p u hu (by rintro rfl; exact unrelated (h.reach hv))
  rcases le_or_gt (A.rank v) (A.rank u) with le|lt
  · exact down_left h eu ne le
  · have ev := h.high p hv hu (Ne.symm ne) lt.le
    have t := (h.order eu).trans lt
    rw [down_right h ev ne lt, down_right h ev (fun eq => t.ne (congrArg A.rank eq)) t,
      peel h p hu (h.closed ev).1 (fun d => unrelated (d.tail ev))]
termination_by A.rank v
decreasing_by exact h.order ev

lemma peel_tip (h : A.Sound) (p : A.Pick P) (hx : A.used x) (hv : A.live v)
    (ne : A.tip x ≠ v) :
    A.dist P (A.tip x) v = A.dist P (P (A.tip x)) v + 1 := by
  apply peel h p (h.tips hx).1 hv
  intro d
  rcases d.cases_head with eq|⟨a,ea,_⟩
  · contradiction
  · exact (h.tips hx).2.2.2 _ ea

lemma equation (h : A.Sound) (p : A.Pick P) (m : A.Pair x y) :
    A.length P x y = A.dist P (P (A.tip x)) (P (A.tip y)) + 2 := by
  have l := (h.closed (p.tip h m)).1
  rw [length, peel_tip h p m.1 (h.tips m.2.1).1 (h.tip_ne m), symm h p l (h.tips m.2.1).1,
    peel_tip h p m.2.1 l (h.internal m.2.1 (p.tip h m)).symm,
    symm h p (h.closed (p.tip h m.symm)).1 l]

lemma restrict {C : Arbor X V} (h : A.Sound) (g : C.Sound) (p : A.Pick P) (q : C.Pick Q)
    (live : ∀ w, C.live w → A.live w) (rank : C.rank = A.rank)
    (pick : ∀ w, C.live w → w ≠ C.root → P w = Q w)
    {u v : V} (hu : C.live u) (hv : C.live v) : A.dist P u v = C.dist Q u v := by
  by_cases ne : u = v
  · rw [ne,self,self]
  rcases le_total (C.rank v) (C.rank u) with le|le
  · have e := g.high q hu hv ne le
    have s := pick u hu (g.ne_root e)
    have l : A.rank v ≤ A.rank u := by rwa [←rank]
    rw [down_left h (h.high p (live _ hu) (live _ hv) ne l) ne l,
      down_left g e ne le,s, restrict h g p q live rank pick (g.closed e).1 hv]
  · have e := g.high q hv hu (Ne.symm ne) le
    have s := pick v hv (g.ne_root e)
    have l : A.rank u ≤ A.rank v := by rwa [←rank]
    rw [right_step h p (live _ hu) (live _ hv) ne l,
      right_step g q hu hv ne le,s, restrict h g p q live rank pick hu (g.closed e).1]
termination_by C.rank u + C.rank v
decreasing_by all_goals have := g.order e; omega

end Arbor
end RMNetwork
