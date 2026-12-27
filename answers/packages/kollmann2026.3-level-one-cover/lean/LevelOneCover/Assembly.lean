module

public import LevelOneCover.Supplies

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool}

lemma Gateway.crown_valid (g : N.Gateway x y) (h : N.Phylo) (e : N.E x y) :
    (N.crown y).Phylo := by
  have below := N.crown_below y
  have d := g.link h.toClean e
  have a := crown_edge.mpr ⟨e,h.toClean.no_back e⟩
  apply phylo_of_degrees
  · apply (below.clean h.toClean).rooted
    intro v m n
    by_cases z : v = y
    · exact ⟨x,z.symm ▸ a⟩
    obtain ⟨u,f⟩ := h.parent (below.nodes m) n
    exact ⟨_,crown_edge.mpr ⟨f,fun p => z (g.shared h.toClean e m (p.tail f))⟩⟩
  intro v m
  by_cases z : v = y
  · subst v
    have k := (below.in_le y).trans
      (in_one.mpr (show ∃ u, N.parents y = {u} from ⟨_,gateway_single h.toClean g e⟩)).le
    have t : (N.crown y).outDegree y = 0 := (mem_leaf.mp d.hole).2
    omega
  have t : ¬ N.Reaches y v := fun p => z (g.shared h.toClean e m p)
  rw [crown_out t,crown_in t]
  exact h.degree (below.nodes m)

lemma Gateway.branch_valid (g : N.Gateway x y) (h : N.Phylo) (e : N.E x y) :
    (N.branch y).Phylo := by
  have incl : (N.branch y).E ≤ N.E := fun _ _ t => (branch_edge.mp t).1
  have c : (N.branch y).Clean := by
    refine ⟨?_,fun u q => h.acyc u (TransGen.mono incl _ _ q)⟩
    intro u f
    obtain ⟨he,hp⟩ := branch_edge.mp f
    exact h.toClean.no_back he hp
  apply phylo_of_degrees
  · apply c.rooted
    intro v m n
    rcases (branch_node m).cases_tail with eq|⟨_,p,f⟩
    · exact (n eq).elim
    exact ⟨_,branch_edge.mpr ⟨f,p⟩⟩
  intro v m
  have p := branch_node m
  rw [branch_out p]
  by_cases z : v = y
  · subst v
    have d : N.inDegree y = 1 := in_one.mpr ⟨_,gateway_single h.toClean g e⟩
    have a : (N.branch y).inDegree y = 0 := indeg_zero.mpr c.root
    rw [h.degree e.right,d,a]
    decide
  rw [g.branch_in p z]
  rcases p.cases_tail with q|⟨_,_,f⟩
  · contradiction
  exact h.degree f.right

lemma Phylo.split (h : N.Phylo) : N.Atom ∨
    ∃ B H : Network, N = B.fill H.root H ∧ B.Link H.root H ∧ B.Phylo ∧ H.Phylo ∧
      B.root ≠ H.root ∧ B.arcs ≠ ∅ ∧ H.arcs ≠ ∅ := by
  by_cases a : N.Atom
  · exact Or.inl a
  right
  unfold Atom at a
  push Not at a
  obtain ⟨⟨x,y⟩,s,n⟩ := a
  have f : N.E x y := s.1
  have g := (h.toRooted.gateway f).mp s
  refine ⟨_,_,(N.branch_fill y).symm,g.link h.toClean f,g.crown_valid h f,g.branch_valid h f,
    (f.nonroot h.toClean).symm,?_,?_⟩
  · exact ne_empty_iff_nonempty.mpr ⟨_,crown_edge.mpr ⟨f,h.toClean.no_back f⟩⟩
  intro z
  have hy : y ∈ (N.branch y).leaves := by rw [empty_leaves z];exact mem_singleton_self _
  have p := (mem_leaf.mp hy).2
  rw [branch_out (y := y) (a := y) .refl] at p
  exact n (mem_leaf.mpr ⟨f.right,p⟩)

lemma assembled_iff : Assembled b N ↔ N.Phylo ∧ Cover b N := by
  constructor
  · intro f
    induction f with
    | base h _ q => exact ⟨h,h.criterion.mpr q⟩
    | join l r _ _ u v =>
      exact ⟨l.phylo u.1 v.1,(l.cover u.1 v.1 r).mpr ⟨u.2,v.2⟩⟩
  rintro ⟨h,f⟩
  induction N using (measure fun X : Network => X.arcs.card).wf.induction generalizing b with
  | h N ih =>
    rcases h.split with a|⟨B,H,rfl,l,g,k,r,m,n⟩
    · exact .base h a (h.criterion.mp f)
    obtain ⟨i,j⟩ := l.less m n
    obtain ⟨u,v⟩ := (l.cover g k r).mp f
    exact .join l r (ih _ i g u) (ih _ j k v)

end
end Network
end LevelOneCover
