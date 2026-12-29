module

public import BlockCover.Commute

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A Y Z K : Finset ℕ} {p q : Pair} {e : Arc} {S I O : List Pair}

def portTest (A : Finset ℕ) (p : Pair) := decide (p.1 ∈ A ∧ p.2 ∈ A)

lemma Factor.extract (k : Factor B x H S I O) (hb : B.Binary) (hh : H.Binary)
    (h : B.Link x H) (a : H.leaves ⊆ A) (d : Disjoint (B.leaves.erase x) A)
    (t : T.Tree) :
    S.filter (portTest A) = I ∧
    S.filter (fun p => !portTest A p) = O.map (act (Equiv.swap x (wins H I))) ∧
    (T.reduce S).leaves = (T.reduce (assemble x H I O)).leaves := by
  induction k generalizing T with
  | @done B O x y ho =>
    have no (p) (m : p ∈ O.map (act (Equiv.swap x y))) : portTest A p = false := by
      rcases (h.cross ho p m).outer with e|e <;> simp [portTest,disjoint_left.mp d e]
    exact ⟨List.filter_eq_nil_iff.mpr (fun p m => by simp [no p m]),
      List.filter_eq_self.mpr (fun p m => by simp [no p m]),rfl⟩
  | @inside B x H p e S I O hp _ ih =>
    obtain ⟨u,v,w⟩ := ih hb (hh.pick p) (h.picked_bottom hh _)
      ((hh.pick_subset p).trans a) d (t.pick p)
    have yes : portTest A p = true := by simp [portTest,a hp.first,a hp.second]
    simp only [List.filter_cons,yes,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,u,v]
    exact ⟨⟨⟩,rfl,w⟩
  | @outside B x H p e S I O hp ne nf k ih =>
    have ep := mem_erase.mpr ⟨ne,hp.first⟩
    have eq := mem_erase.mpr ⟨nf,hp.second⟩
    have zp := disjoint_left.mp d ep
    have zq := disjoint_left.mp d eq
    obtain ⟨i,_⟩ := k.rows (hb.pick p) hh
    obtain ⟨u,v,w⟩ := ih (hb.pick p) hh (h.picked_top hb ne) a
      (d.mono_left (erase_subset_erase _ (hb.pick_subset p))) (t.pick p)
    have wi := a (i.winner hh)
    have fix : act (Equiv.swap x (wins H I)) p = p :=
      Prod.ext (Equiv.swap_apply_of_ne_of_ne ne (ne_of_mem_of_not_mem wi zp).symm)
        (Equiv.swap_apply_of_ne_of_ne nf (ne_of_mem_of_not_mem wi zq).symm)
    have no : portTest A p = false := by simp [portTest,zp]
    have outside (q) (m : q ∈ I) : Apart p q := by
      obtain ⟨_,l,r⟩ := i.label m
      exact ⟨(ne_of_mem_of_not_mem (a l) zp).symm,(ne_of_mem_of_not_mem (a r) zp).symm,
        (ne_of_mem_of_not_mem (a l) zq).symm,(ne_of_mem_of_not_mem (a r) zq).symm⟩
    simp only [List.filter_cons,no,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,u,v,
      assemble,List.map_cons,fix]
    exact ⟨⟨⟩,⟨⟩,w.trans (t.bubble outside _)⟩

lemma Network.Link.strip (l : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (m : MinimalReduction (B.fill x H) S) :
    let i := S.filter (portTest H.leaves)
    let o := S.filter (fun p => !portTest H.leaves p)
    MinimalReduction H i ∧
    MinimalReduction (B.fill x (tip (wins H i))) o ∧
    ∀ T : Network, T.Tree → (T.reduce (i ++ o)).leaves = (T.reduce S).leaves := by
  obtain ⟨I,O,k⟩ := l.factor hb hh m
  obtain ⟨i,o⟩ := k.rows hb hh
  obtain ⟨f,g,_⟩ := k.extract hb hh l Subset.rfl l.sep
    (show (tip 0).Tree from ⟨tip_binary _,tip_ret _⟩)
  have z : B.Link x (tip (wins H I)) :=
    l.bottom_sub (by rw [tip_nodes,singleton_subset_iff];exact H.leaf_nodes (i.winner hh))
  dsimp only
  rw [f,g,z.end_fill]
  exact ⟨i,o.rename hb _,fun _ t => (k.extract hb hh l Subset.rfl l.sep t).2.2.symm⟩

end
end BlockCover
