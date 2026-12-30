module

public import LevelOneCover.Join
public import LevelOneCover.Generate

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool} {k : ℕ}

lemma Link.frame (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (u : H.TreeDisplay U) (m : x ∈ T.leaves) :
    Frame B H T U x :=
  ⟨h,g,h.display t.display,g.display u.display,u.single,l,l.display t.display u.display m,
    l.top_sub t.display.nodes m,l.bottom_sub u.display.nodes,r⟩

lemma Link.skips (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (m : x ∉ T.leaves) : Skip B H T x :=
  ⟨h,g,h.display t.display,l,l.sep.mono_left fun _ e =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem e m,t.display.leaves e⟩,m,r⟩

lemma Link.supply (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) (a : 1 ≤ k) :
    Supplies b (B.fill x H) k ↔ Supplies b B k ∧ Supplies true H k := by
  constructor
  · intro f
    constructor
    · intro T t n
      by_cases m : x ∈ T.leaves
      · obtain ⟨y,d⟩ := g.toClean.leaves
        have u := g.tip d
        have fr := l.frame h g r t u m
        have q := (l.trees h g).mpr (Or.inr ⟨_,_,t,u,m,rfl⟩)
        have e := fr.out.count
        rw [tip_leaves,card_singleton] at e
        exact (fr.parts.mp (f _ q (by omega))).1
      exact (l.skips h g r t m).project (f _ ((l.trees h g).mpr (.inl ⟨t,m⟩)) n) le_rfl
    intro U u n
    have t := h.tip l.hole
    have m : x ∈ (tip x).leaves := by simp
    have fr := l.frame h g r t u m
    have q := (l.trees h g).mpr (Or.inr ⟨_,_,t,u,m,rfl⟩)
    exact (fr.parts.mp (f _ q (by rwa [fill_tip]))).2
  rintro ⟨f,q⟩ M m n
  rcases (l.trees h g).mp m with ⟨t,d⟩|⟨T,U,t,u,v,rfl⟩
  · obtain ⟨y,e⟩ := g.toClean.leaves
    obtain ⟨_,s⟩ := (g.row_tip e).mp (q _ (g.tip e) (by simpa))
    exact (l.skips h g r t d).compose (f _ t n) s
  have fr := l.frame h g r t u v
  have c := fr.out.count
  have p := card_pos.mpr fr.first.toClean.leaves
  have z := card_pos.mpr fr.second.toClean.leaves
  exact fr.compose (f _ t (by omega)) (q _ u (by omega))

lemma Phylo.enough (h : N.Phylo) (n : N.leaves.card ≤ k) :
    Supplies b N k ↔ Cover b N := by
  rw [h.all]
  exact ⟨fun f _ d => f _ d ((card_le_card d.display.leaves).trans n),fun q _ d _ => q _ d⟩

lemma Link.cover (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    Cover b (B.fill x H) ↔ Cover b B ∧ Cover true H := by
  have a := card_pos.mpr h.toClean.leaves
  have c := card_pos.mpr g.toClean.leaves
  have d := l.count
  let k := (B.fill x H).leaves.card
  have q : 1 ≤ k := by unfold k;omega
  have z := l.supply (b := b) h g r q
  rwa [(l.phylo h g).enough le_rfl,h.enough (by unfold k;omega),
    g.enough (by unfold k;omega)] at z

end
end Network
end LevelOneCover
