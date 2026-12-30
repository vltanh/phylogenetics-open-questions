module
public import RMNetwork.Scale
public import RMNetwork.Adjacent
public import RMNetwork.Restrict
public import RMNetwork.Extend
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

lemma Sound.root_cases (h : A.Sound) : A.Leaf A.root ∨ A.Split A.root := by
  rcases h.shape h.root with l|s|⟨⟨a,b,m⟩,_⟩
  · exact .inl l
  · exact .inr s
  · exact (h.source _ m.left).elim

lemma alone (h : A.Sound) (l : A.Leaf A.root) (hv : A.live v) : v = A.root := by
  rcases (h.reach hv).cases_head with d|⟨a,e,_⟩
  · exact d.symm
  · exact (l.2.2 _ e).elim

lemma Sound.shrink [Fintype V] (h : A.Sound) (s : A.Split A.root) :
    ∃ x y u v, A.Reduce x y u v := by
  let S := univ.filter A.Split
  obtain ⟨v,hv,high⟩ := S.exists_max_image A.rank ⟨_,mem_filter.mpr ⟨mem_univ _,s⟩⟩
  obtain ⟨_,a,b,f,stem⟩ := (mem_filter.mp hv).2
  have low {w} (live : A.live w) (lt : A.rank v < A.rank w) : A.Leaf w ∨ A.Join w := by
    rcases h.shape live with l|sp|j
    · exact .inl l
    · exact (lt.not_ge (high w (mem_filter.mpr ⟨mem_univ _,sp⟩))).elim
    · exact .inr j
  have tip {w t} (lt : A.rank v < A.rank w) (e : A.Stem t w) : ∃ x, A.used x ∧ A.tip x = w := by
    rcases low (h.closed e.1).2 lt with l|⟨⟨i,j,m⟩,_⟩
    · exact l.2.1
    · exact (m.not_stem e).elim
  obtain ⟨x,hx,tx⟩ := tip (h.order f.left) stem
  rcases low (h.closed f.right).2 (h.order f.right) with l|⟨⟨i,j,m⟩,c,e,_⟩
  · obtain ⟨y,hy,ty⟩ := l.2.1
    have ne : x ≠ y := fun eq => f.1 (tx.symm.trans ((congrArg A.tip eq).trans ty))
    refine ⟨x,y,v,v,.inl ⟨rfl,⟨hx,hy,ne⟩,?_⟩⟩
    rwa [tx,ty]
  · obtain ⟨y,hy,ty⟩ := tip ((h.order f.right).trans (h.order e.1)) e
    have ne : x ≠ y := by
      rintro rfl
      have ec := e.1
      rw [←ty] at ec
      exact (h.ne f.right) ((h.tipStem hx ec).2 _ (by rw [tx]; exact f.left))
    refine ⟨x,y,v,b,.inr ⟨⟨hx,hy,ne⟩,by rwa [tx],?_,by rw [ty]; exact e.1⟩⟩
    rcases (m.2 v).mp f.right with eq|eq
    · exact ⟨j,eq.symm ▸ m⟩
    · exact ⟨i,eq.symm ▸ m.symm⟩

lemma Sound.short [Fintype V] (h : A.Sound) (m : A.Pair x y) : A.Short := by
  rcases h.root_cases with l|s
  · exact (h.tip_ne_root m (alone h l (h.tips m.1).1)).elim
  obtain ⟨a,b,u,v,⟨_,c⟩|c⟩ := h.shrink s
  · exact .inl ⟨_,_,_,c⟩
  · exact .inr ⟨_,_,c.varies h⟩

private lemma single [Fintype W] (h : A.Sound) (g : B.Sound) (s : A.Same B 1 1)
    (l : A.Leaf A.root) : A.Match B := by
  have l' : B.Leaf B.root := by
    rcases g.root_cases with f|r
    · exact f
    obtain ⟨x,y,u,v,d⟩ := g.shrink r
    have m := s.symm.pair d.pair
    exact (h.tip_ne_root m (alone h l (h.tips m.1).1)).elim
  refine ⟨fun _ => B.root,⟨fun _ _ => g.root,?_,?_⟩,?_,?_⟩
  · exact fun a ha b hb _ => (alone h l ha).trans (alone h l hb).symm
  · exact fun b hb => ⟨A.root,h.root,(alone g l' hb).symm⟩
  · exact fun x hx => (alone g l' (g.tips ((s.labels _).mp hx)).1).symm
  · intro a b _ hb
    rw [alone h l hb]
    exact iff_of_false (h.source _) (g.source _)

theorem reconstruct [Fintype V] [Fintype W] {A : Arbor X V} {B : Arbor X W}
    (h : A.Sound) (g : B.Sound) (s : A.Same B 1 1) : A.Match B := by
  rcases h.root_cases with l|f
  · exact single h g s l
  obtain ⟨x,y,u,v,e⟩ := h.shrink f
  obtain ⟨i,j,d,k⟩ := s.reduce h g e
  exact extend_match h g e d k
    (reconstruct (trim_sound h e) (trim_sound g d) (trim_same h g e d k s))
termination_by (univ.filter A.live).card
decreasing_by
  apply card_lt_card
  constructor
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1⟩
  · intro sub
    have t := sub (mem_filter.mpr ⟨mem_univ _,(h.tips e.pair.1).1⟩)
    exact (mem_filter.mp t).2.2.1 rfl

end Arbor
end RMNetwork
