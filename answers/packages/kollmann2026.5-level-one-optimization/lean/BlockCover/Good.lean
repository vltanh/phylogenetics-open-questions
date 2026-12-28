module

public import BlockCover.Forms

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Network

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A Y Z K : Finset ℕ} {p q : Pair} {e : Arc} {S I O : List Pair}

def Good (N : Network) := N.reticulations = ∅ ∨ ShortRootGall N

lemma Link.good (l : B.Link H.root H) (b : B.Binary) (k : H.Binary) (m : B.arcs ≠ ∅) :
    (B.fill H.root H).Good ↔ B.Good ∧ H.reticulations = ∅ := by
  have hr : B.root ≠ H.root := fun e => m (congrArg arcs
    (tip_of_root b.rooted (e.symm ▸ l.hole)))
  have eq := l.ret b k
  rw [fill_self_root] at eq ⊢
  simp only [Good,ShortRootGall,eq,union_eq_empty,mem_union]
  have top {v : ℕ} (h : B.E B.root v ∨ H.E B.root v) : B.E B.root v :=
    h.resolve_right (fun e => l.above (root_mem _) hr e.left)
  have back {u v : ℕ} (h : v ∈ B.nodes) (e : B.E u v ∨ H.E u v) : B.E u v :=
    e.resolve_right (fun f => k.clean.root u ((l.apart v h f.right) ▸ f))
  constructor
  · rintro (⟨be,ke⟩|⟨v,h,g⟩)
    · exact ⟨Or.inl be,ke⟩
    have p : v ∈ B.nodes := by
      rcases g with ⟨f,_⟩|⟨s,t,n,f,g,u,w⟩
      · exact (top f).right
      rcases u with e|e
      · exact (show B.E s v from e).right
      have i := l.apart _ (top f).right (show H.E s v from e).left
      rcases w with w|w
      · exact (show B.E t v from w).right
      exact (n (i.trans (l.apart _ (top g).right (show H.E t v from w).left).symm)).elim
    have ke : H.reticulations = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      have t := mem_union_right B.reticulations hw
      rw [h,mem_singleton] at t
      subst w
      exact ret_nonroot k hw (l.apart _ p (mem_ret.mp hw).1)
    rw [ke,union_empty] at h
    refine ⟨Or.inr ⟨v,h,?_⟩,ke⟩
    rcases g with ⟨f,g|g⟩|⟨s,t,n,f,g,u,w⟩
    · obtain ⟨s,j,e⟩ := g
      exact Or.inl ⟨top f,Or.inl ⟨s,top j,back p e⟩⟩
    · obtain ⟨s,t,j,e,y⟩ := g
      exact Or.inl ⟨top f,Or.inr ⟨s,t,top j,back (back p y).left e,back p y⟩⟩
    exact Or.inr ⟨s,t,n,top f,top g,back p u,back p w⟩
  rintro ⟨be|⟨v,h,g⟩,ke⟩
  · exact Or.inl ⟨be,ke⟩
  refine Or.inr ⟨v,by rw [ke,union_empty,h],?_⟩
  rcases g with ⟨f,⟨s,j,e⟩|⟨s,t,j,e,y⟩⟩|⟨s,t,n,f,j,e,w⟩
  · exact Or.inl ⟨Or.inl f,Or.inl ⟨s,Or.inl j,Or.inl e⟩⟩
  · exact Or.inl ⟨Or.inl f,Or.inr ⟨s,t,Or.inl j,Or.inl e,Or.inl y⟩⟩
  exact Or.inr ⟨s,t,n,Or.inl f,Or.inl j,Or.inl e,Or.inl w⟩

lemma Gall.good_rows (g : N.Gall r) (p : N.Good) : Universal N := by
  rcases p with h|⟨v,h,d⟩
  · exact (notMem_empty _ (h ▸ g.hybrid)).elim
  rw [g.ret,singleton_inj] at h
  subst v
  rcases d with ⟨e,⟨s,k,f⟩|⟨s,t,k,u,f⟩⟩|⟨s,t,n,f,w,e,p⟩
  · obtain ⟨σ,rfl⟩ := g.triangle_form e k f
    have h : Universal C := universal_check (S := [(4,3),(4,3)]) C_binary
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact h.rename C_binary σ
  · obtain ⟨σ,rfl⟩ := g.shortcut_form k u e f
    exact J_table.universal.rename J_binary σ
  obtain ⟨σ,rfl⟩ := g.diamond_form f w e p n
  exact D_table.universal.rename D_binary σ

end Network
end
end BlockCover
