module
public import RMNetwork.Arbor
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

lemma Fork.left (e : A.Fork u v w) : A.edge u v := (e.2 v).mpr (.inl rfl)
lemma Fork.right (e : A.Fork u v w) : A.edge u w := (e.2 w).mpr (.inr rfl)
lemma Fork.symm (e : A.Fork u v w) : A.Fork u w v :=
  ⟨e.1.symm, fun a => (e.2 a).trans or_comm⟩

lemma Merge.left (e : A.Merge a b v) : A.edge a v := (e.2 a).mpr (.inl rfl)
lemma Merge.right (e : A.Merge a b v) : A.edge b v := (e.2 b).mpr (.inr rfl)
lemma Merge.symm (e : A.Merge a b v) : A.Merge b a v :=
  ⟨e.1.symm, fun t => (e.2 t).trans or_comm⟩

lemma Fork.unique (e : A.Fork u v w) (hv : A.edge u a) (hw : A.edge u b) (ne : a ≠ b) :
    A.Fork u a b := by
  rcases (e.2 a).mp hv with rfl|rfl <;> rcases (e.2 b).mp hw with rfl|rfl <;>
    first | exact e | exact e.symm | exact (ne rfl).elim

lemma Merge.not_stem (m : A.Merge a b v) (s : A.Stem u v) : False :=
  m.1 ((s.2 a m.left).trans (s.2 b m.right).symm)

lemma Sound.ne_root (h : A.Sound) (e : A.edge u v) : v ≠ A.root := by
  rintro rfl
  exact h.source u e

lemma Sound.ne (h : A.Sound) (e : A.edge u v) : u ≠ v :=
  fun eq => (h.order e).ne (congrArg A.rank eq)

lemma Sound.stem (h : A.Sound) (e : A.edge u v) (base : A.Base v) : A.Stem u v := by
  rcases base with eq|⟨a,s⟩
  · exact (h.ne_root e eq).elim
  · rwa [s.2 u e]

lemma Sound.tipStem (h : A.Sound) (hx : A.used x) (e : A.edge u (A.tip x)) :
    A.Stem u (A.tip x) := h.stem e (h.tips hx).2.1

lemma Sound.internal (h : A.Sound) (hx : A.used x) (e : A.edge u v) : u ≠ A.tip x := by
  rintro rfl
  exact (h.tips hx).2.2.2 _ e

lemma Sound.join (h : A.Sound) (e : A.Merge a b v) : A.Join v := by
  rcases h.shape (h.closed e.left).2 with l|s|j
  · exact (e.not_stem (h.stem e.left l.1)).elim
  · exact (e.not_stem (h.stem e.left s.1)).elim
  · exact j

lemma Sound.fork (h : A.Sound) (ev : A.edge u v) (ew : A.edge u w) (ne : v ≠ w) :
    A.Fork u v w := by
  rcases h.shape (h.closed ev).1 with l|⟨_,a,b,f,_⟩|⟨_,c,_,uniq⟩
  · exact (l.2.2 _ ev).elim
  · exact f.unique ev ew ne
  · exact (ne ((uniq v ev).trans (uniq w ew).symm)).elim

lemma Sound.split (h : A.Sound) (f : A.Fork u v w) : A.Split u := by
  rcases h.shape (h.closed f.left).1 with l|s|⟨_,c,_,uniq⟩
  · exact (l.2.2 _ f.left).elim
  · exact s
  · exact (f.1 ((uniq v f.left).trans (uniq w f.right).symm)).elim

lemma Sound.incoming (h : A.Sound) (hv : A.live v) (ne : v ≠ A.root) :
    ∃ u, A.edge u v := by
  suffices A.Base v ∨ A.Join v by
    rcases this with (eq|⟨a,s⟩)|⟨⟨a,b,m⟩,_⟩
    · contradiction
    · exact ⟨a,s.1⟩
    · exact ⟨a,m.left⟩
  rcases h.shape hv with l|s|j
  · exact Or.inl l.1
  · exact Or.inl s.1
  · exact Or.inr j

lemma Sound.reach (h : A.Sound) {v : V} (hv : A.live v) :
    Relation.ReflTransGen A.edge A.root v := by
  by_cases eq : v = A.root
  · exact eq ▸ Relation.ReflTransGen.refl
  obtain ⟨u,e⟩ := h.incoming hv eq
  exact (h.reach (h.closed e).1).tail e
termination_by A.rank v
decreasing_by exact h.order e

lemma Sound.weak (h : A.Sound) (d : Relation.ReflTransGen A.edge u v) :
    A.rank u ≤ A.rank v := by
  induction d with
  | refl => exact le_rfl
  | tail _ e ih => exact le_trans ih (h.order e).le

lemma Sound.minimal (h : A.Sound) (hv : A.live v) : A.rank A.root ≤ A.rank v :=
  h.weak (h.reach hv)

lemma Sound.before (h : A.Sound) (hv : A.live v) (ne : v ≠ A.root) :
    A.rank A.root < A.rank v := by
  obtain ⟨u,e⟩ := h.incoming hv ne
  exact lt_of_le_of_lt (h.minimal (h.closed e).1) (h.order e)

lemma Sound.tip_ne (h : A.Sound) (p : A.Pair x y) : A.tip x ≠ A.tip y :=
  fun e => p.2.2 (h.inj p.1 p.2.1 e)

lemma Pair.symm (p : A.Pair x y) : A.Pair y x := ⟨p.2.1,p.1,p.2.2.symm⟩

lemma Sound.tip_ne_root (h : A.Sound) (p : A.Pair x y) : A.tip x ≠ A.root := by
  intro e
  have d := h.reach (h.tips p.2.1).1
  rw [← e] at d
  rcases d.cases_head with bad|⟨v,ev,_⟩
  · exact h.tip_ne p bad
  · exact (h.tips p.1).2.2.2 _ ev

lemma Sound.pick (h : A.Sound) : ∃ P, A.Pick P := by
  have : Nonempty V := ⟨A.root⟩
  choose! P hp using fun v => h.incoming (v := v)
  exact ⟨P,hp⟩

variable {P : V → V}

lemma Pick.stem (p : A.Pick P) (h : A.Sound) (s : A.Stem u v) : P v = u :=
  s.2 _ (p v (h.closed s.1).2 (h.ne_root s.1))

lemma Pick.tip (p : A.Pick P) (h : A.Sound) (m : A.Pair x y) : A.edge (P (A.tip x)) (A.tip x) :=
  p _ (h.tips m.1).1 (h.tip_ne_root m)

lemma Pick.change (p : A.Pick P) (e : A.edge u v) :
    A.Pick (Function.update P v u) := by
  intro w hw ne
  by_cases eq : w = v
  · subst w; rwa [Function.update_self]
  · rw [Function.update_of_ne eq]
    exact p w hw ne

end Arbor
end RMNetwork
