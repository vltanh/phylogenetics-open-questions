module

public import ReticulateTargets.Bypass

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}
variable {N M : Network} {a b r v : ℕ}

lemma Network.Bypass.different (d : T.Bypass v a r b) (h : T.Binary) (k : T.PickAt p e) :
    e.2 ∈ T.reticulations := by
  obtain ⟨u,w,hu,hw,t⟩ := k.bases
  have f := (parents_unique.mp hu u).mpr rfl
  have g := (parents_unique.mp hw w).mpr rfl
  rcases t with ⟨rfl,rfl⟩|⟨_,r,_,rfl⟩
  · have eq : ∀ t ∈ T.leaves, T.E u t := by
      intro t ht
      have h₁ := k.first
      have h₂ := k.second
      have hn := k.ne
      rw [d.leaves,mem_insert,mem_singleton] at h₁ h₂ ht
      have : t = p.1 ∨ t = p.2 := by grind
      exact this.elim (fun e => e.symm ▸ f) (fun e => e.symm ▸ g)
    have va := (parents_unique.mp (d.side.leaf_column h d.upper_leaf) u).mp (eq a d.upper_leaf)
    have vb := (parents_unique.mp (d.lower.leaf_column h d.lower_leaf) u).mp (eq b d.lower_leaf)
    exact (d.ne (va.symm.trans vb)).elim
  exact mem_ret.mpr ⟨f.left,r⟩

lemma Network.Bypass.double (d : T.Bypass v a r b) (h : T.Binary) (k : T.PickAt p e) :
    (T.pick p).leaves = T.leaves := by
  refine Subset.antisymm (h.pick_subset p) ?_
  intro w hw
  rw [(k.moves h).1.leaves]
  exact trim_leaf_keep hw (fun eq => leaf_not_ret h hw (eq ▸ d.different h k))

lemma lost_pair (h : N.Binary) (s : MinimalReduction N S)
    (l : M.leaves = {a,b}) (n : a ≠ b) (w : x ∈ M.leaves) (e : x ∉ N.leaves) :
    ¬Reduced N M S false := by
  induction S generalizing N with
  | nil =>
    intro r
    have c : M.leaves.card = 2 := by simp [l,n]
    exact two_large c r.1
  | cons p S ih =>
    have eq : M.pick p = M := by
      rcases M.pick_cases p with o|⟨_,k⟩
      · exact o
      have t := s.label List.mem_cons_self
      have h₁ := k.first
      have h₂ := k.second
      rw [l,mem_insert,mem_singleton] at w h₁ h₂
      have : x = p.1 ∨ x = p.2 := by grind
      exact (e (this.elim (fun f => f.symm ▸ t.2.1) (fun f => f.symm ▸ t.2.2))).elim
    intro r
    apply ih (h.pick p) (s.tail h) (fun he => e (h.pick_subset p he))
    have c := r.1
    rw [reduce_cons,eq] at c
    exact ⟨c,by simp⟩

lemma Network.Bypass.tree_miss (d : T.Bypass v a r b) (h : T.Binary) (t : N.Tree)
    (s : MinimalReduction N S) : ¬Reduced N T S false := by
  induction S generalizing N with
  | nil =>
    intro r
    exact notMem_empty _ (r.1 ▸ show (v,a) ∈ (T.reduce []).arcs from d.side)
  | cons p S ih =>
    intro r
    have z := s.tail t.1
    obtain ⟨_,k⟩ := s.first
    have c := r.1
    rw [reduce_cons] at c
    rcases T.pick_cases p with eq|⟨_,kp⟩
    · rw [eq] at c
      exact ih (t.pick p) z ⟨c,by simp⟩
    have eq := d.double h kp
    exact lost_pair (t.1.pick p) z (eq.trans d.leaves) d.distinct
      (show p.1 ∈ (T.pick p).leaves by rw [eq];exact kp.first) (t.drop k) ⟨c,by simp⟩

def Long (N : Network) (r : ℕ) : Prop :=
  ∃ v ∈ N.nodes, v ∉ N.leaves ∧ v ≠ N.root ∧ v ≠ r ∧ ¬N.E v r

lemma long_miss (g : N.Gall r) (bad : Long N r) : Miss N false true := by
  obtain ⟨v,hv,hn,ne,nr,no⟩ := bad
  obtain ⟨a,_,f,_,ha,_⟩ := g.side hv hn ne nr
  obtain ⟨b,hb,e⟩ := g.child
  obtain ⟨M,t,d⟩ := g.bypass hv hn ne nr f e ha
  have mt := t.binary g.binary
  have rt : M.reticulations = {r} :=
    Subset.antisymm ((t.ret g.binary).trans (subset_of_eq g.ret))
      (singleton_subset_iff.mpr (d.ret mt.loose))
  refine ⟨M,t,by simp [d.leaves,d.distinct],by simp [rt],?_⟩
  rintro (_|⟨p,S⟩) m _ red
  · exact g.nonempty m.2.2
  obtain ⟨q,k⟩ := m.first
  obtain ⟨_,hx,hy,hq⟩ := g.first k
  have xb := (children_unique.mp (child_of_one (ret_degree g.binary g.hybrid) e) _).mp hx
  have ny : p.2 ∉ M.leaves := by
    rw [d.leaves,mem_insert,mem_singleton]
    rintro (y|y)
    · have eq := (parents_unique.mp (f.leaf_column g.binary ha) _).mp (y ▸ hy)
      exact no (eq ▸ hq)
    exact k.ne (xb.trans y.symm)
  have c := red.1
  rw [reduce_cons,pick_noop (Or.inr (Or.inl ny))] at c
  exact d.tree_miss mt (g.after k) (m.tail g.binary) ⟨c,by simp⟩

end
end ReticulateTargets
