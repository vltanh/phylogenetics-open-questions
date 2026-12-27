module

public import NetworkNodalBounds.Ports

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Plan
variable {n : ℕ} (p : Plan n) {x y z : p.Port} {i j : Fin n}

theorem single_in (a : p.along x y) (b : p.along z y) : x = z := by
  have he := a.1.trans b.1.symm
  apply p.eq he
  rcases lt_trichotomy (p.tick x) (p.tick z) with h|h|h
  · exact (b.2.1.not_ge (a.2.2 _ he.symm h)).elim
  · exact h
  exact (a.2.1.not_ge (b.2.2 _ he h)).elim

theorem single_out (a : p.along x y) (b : p.along x z) : y = z :=
  p.eq (a.1.symm.trans b.1)
    (le_antisymm (a.2.2 _ b.1.symm b.2.1) (b.2.2 _ a.1.symm a.2.1))

theorem tree_iff (x : p.Port) : p.net.IsTreeVertex x ↔
    (p.val.born (p.line x)).val < p.tick x := by
  change (p.net.parents x).card ≤ 1 ↔ _
  rw [card_le_one]
  constructor
  · intro g
    by_contra hn
    obtain ⟨hs,i,j,hi,hj,hne⟩ := (p.merge_iff _).mp
      (le_antisymm (le_of_not_gt hn) (p.born_le x))
    obtain ⟨y,hy,cy⟩ := p.cross_exists hs hi
    obtain ⟨z,hz,cz⟩ := p.cross_exists hs hj
    have he := g _ (mem_parents.mpr ((p.edge _ _).mpr (Or.inr cy)))
      _ (mem_parents.mpr ((p.edge _ _).mpr (Or.inr cz)))
    exact hne (hy.symm.trans ((congrArg p.line he).trans hz))
  intro hl y hy z hz
  rcases (p.edge _ _).mp (mem_parents.mp hy) with a|a <;>
    rcases (p.edge _ _).mp (mem_parents.mp hz) with b|b
  · exact p.single_in a b
  · exact (p.along_not_start a b.2.2).elim
  · exact (p.along_not_start b a.2.2).elim
  have he : p.line y = p.line z := by
    by_contra hn
    have hm := (p.merge_iff x).mpr ⟨a.2.2,_,_,a.1,b.1,hn⟩
    exact hl.ne hm.symm
  exact p.eq he (a.2.1.symm.trans b.2.1)

theorem nontree_iff (x : p.Port) :
    ¬p.net.IsTreeVertex x ↔ p.tick x = (p.val.born (p.line x)).val := by
  rw [p.tree_iff]
  have := p.born_le x
  omega

theorem has_child (h : p.link x y) : p.tick x < n := by
  rcases h with a|a
  · exact a.2.1.trans_le (p.tip_le _)
  rw [← a.2.1]
  exact (p.val.born _).isLt

theorem dead_iff (x : p.Port) : p.net.outDegree x = 0 ↔ p.tick x = n := by
  constructor
  · intro h
    by_contra he
    obtain ⟨y,a⟩ := p.out_line (lt_of_le_of_ne (p.tip_le x) he)
    exact (pos_out ((p.edge _ _).mpr (Or.inl a))).ne' h
  intro he
  change (p.net.children x).card = 0
  rw [card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr fun y hy =>
    (p.has_child ((p.edge _ _).mp (mem_children.mp hy))).ne he

theorem along_tree (a : p.along x y) : p.net.IsTreeVertex y := by
  by_contra hn
  exact p.along_not_start a ((p.merge_iff _).mp ((p.nontree_iff _).mp hn)).1

theorem hybrid_out (h : ¬p.net.IsTreeVertex x) :
    p.net.outDegree x = 1 ∧ ∀ y, p.net.arc x y = true → p.net.IsTreeVertex y := by
  have he := (p.nontree_iff _).mp h
  have aux (y) (hy : p.net.arc x y = true) : p.along x y := by
    rcases (p.edge _ _).mp hy with a|a
    · exact a
    have hb : p.val.branch (p.line x) (p.tick x) := ⟨_,a.1,a.2.1⟩
    exact ((p.branch_gt hb).1.ne he.symm).elim
  obtain ⟨y,hy⟩ := p.out_line (x:=x) (by rw [he];exact (p.val.born _).isLt)
  refine ⟨?_,fun v hv => p.along_tree (aux _ hv)⟩
  change (p.net.children x).card = 1
  refine card_eq_one.mpr ⟨y,?_⟩
  ext z
  rw [mem_children,mem_singleton]
  exact ⟨fun hh => p.single_out (aux _ hh) hy,fun hzy => hzy.symm ▸ (p.edge _ _).mpr (Or.inl hy)⟩

theorem tree_out (h : p.net.IsTreeVertex x) : p.net.outDegree x ≠ 1 := by
  intro ho
  have ht : p.tick x < n :=
    lt_of_le_of_ne (p.tip_le x) (fun e => by have := (p.dead_iff _).mpr e;omega)
  have hb : p.val.branch (p.line x) (p.tick x) := by
    rcases x.property with he|he|he
    · exact (ht.ne he).elim
    · exact he
    exact (((p.tree_iff _).mp h).ne he.2).elim
  obtain ⟨y,hy⟩ := p.out_line ht
  obtain ⟨z,hz⟩ := p.cross_out hb
  have eq := unique_out ho ((p.edge _ _).mpr (Or.inl hy)) ((p.edge _ _).mpr (Or.inr hz))
  exact p.cross_ne hz (hy.1.trans (congrArg p.line eq))

theorem temporal (h : p.net.arc x y = true) :
    (p.net.IsTreeVertex y → p.tick x < p.tick y) ∧
    (¬p.net.IsTreeVertex y → p.tick x = p.tick y) := by
  rcases (p.edge _ _).mp h with a|a
  · exact ⟨fun _ => a.2.1,fun e => (e (p.along_tree a)).elim⟩
  rw [← a.2.1,p.tree_iff]
  have := p.born_le y
  omega

def height (x : p.Port) := p.tick x + (p.val.born (p.line x)).val

theorem step (h : p.net.arc x y = true) : p.height x < p.height y := by
  unfold height
  rcases (p.edge _ _).mp h with a|a
  · rw [a.1]
    exact Nat.add_lt_add_right a.2.1 _
  have hb : (p.val.born (p.line x)).val < (p.val.born (p.line y)).val :=
    p.property.2.1 _ _ a.1
  have := p.born_le y
  rw [← a.2.1]
  omega

theorem rooted (x : p.Port) : p.net.Reaches p.net.root x := by
  induction x using WellFounded.induction (measure p.height).wf with
  | h x ih =>
    by_cases he : x = p.net.root
    · rw [he];exact reaches_self _
    obtain ⟨y,hy⟩ := p.entry he
    have a := (p.edge _ _).mpr hy
    exact reaches_trans (ih _ (p.step a)) (edge_reaches a)

theorem decoded {n : ℕ} (p : Plan n) : p.net.IsTCTC := by
  refine ⟨?_,p.rooted,?_,?_,?_,fun _ => p.tree_out,fun _ => p.hybrid_out,?_,p.tick,fun _ _ => p.temporal⟩
  · change (p.net.parents _).card = 0
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun y hy =>
      p.no_entry y ((p.edge _ _).mp (mem_parents.mp hy))
  · intro v r hr
    have := length_weight p.height (fun _ _ => p.step) hr
    have := length_pos hr
    omega
  · intro i j he
    exact congrArg p.line he
  · intro x
    rw [p.dead_iff]
    exact ⟨fun h => ⟨p.line x,p.eq rfl h.symm⟩,fun ⟨_,e⟩ => e ▸ rfl⟩
  · intro x hx
    have ht := lt_of_le_of_ne (p.tip_le x) (fun e => hx.ne' ((p.dead_iff _).mpr e))
    obtain ⟨y,hy⟩ := p.out_line ht
    exact ⟨y,(p.edge _ _).mpr (Or.inl hy),p.along_tree hy⟩

end Plan

end NetworkNodalBoundsChallenge
