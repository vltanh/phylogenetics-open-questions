module

public import ReticulateTargets.LongArm

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {r : ℕ}

lemma chain_walk {L : List ℕ} (p : (x::L).IsChain N.E) (hy : y ∈ L) :
    N.Before x y := by
  induction L generalizing x with
  | nil => simp at hy
  | cons a L ih =>
    rw [List.isChain_cons_cons] at p
    rcases List.mem_cons.mp hy with eq|h
    · subst y;exact p.1.path
    exact p.1.path.trans (ih p.2 h)

lemma chain_simple (h : N.Clean) {L : List ℕ} (p : L.IsChain N.E) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    exact List.nodup_cons.mpr ⟨fun t => h.acyc _ (chain_walk p t),ih p.tail⟩

lemma Atom.chain (a : N.Atom) (p : N.Before x y) (hy : y ∉ N.leaves)
    {L : List ℕ} (k : (y::L).IsChain (arcRel (cycleArcs N))) :
    ∃ M, (x::(M ++ y::L)).IsChain (arcRel (cycleArcs N)) := by
  induction p generalizing L with
  | single e => exact ⟨[],List.isChain_cons_cons.mpr ⟨a.cycle e hy,k⟩⟩
  | @tail u v _ e ih =>
    obtain ⟨M,q⟩ := ih e.not_leaf
      (List.isChain_cons_cons.mpr ⟨a.cycle e hy,k⟩)
    exact ⟨M ++ [u],by simpa using q⟩

lemma Gall.two (g : N.Gall r) :
    ((cycleArcs N).filter fun e => e.1 = N.root).card = 2 := by
  have eq : ((cycleArcs N).filter fun e => e.1 = N.root) =
      (N.arcs.filter fun e => e.1 = N.root) := by
    ext ⟨u,v⟩
    simp only [mem_filter]
    exact ⟨fun ⟨e,t⟩ => ⟨(mem_cycle.mp e).1,t⟩,by
      rintro ⟨e,rfl⟩
      exact ⟨g.atom.cycle e (g.root_child e),rfl⟩⟩
  rw [eq,card_children]
  exact g.binary.root_two g.nonempty

lemma Gall.lengths (g : N.Gall r) : ShortArms N ↔ ¬Long N r := by
  constructor
  · rintro sh ⟨v,hv,hn,ne,nr,bad⟩
    obtain ⟨M,q⟩ := g.atom.chain (strict_of_ne (g.flow hv hn) nr) g.hybrid_open
      (L := []) (by simp)
    have pos : M ≠ [] := by
      rintro rfl
      exact bad (mem_cycle.mp (List.isChain_cons_cons.mp q).1).1
    obtain ⟨L,p⟩ := g.atom.chain (strict_of_ne (g.binary.reachable hv) ne.symm) hn q
    have k := chain_simple g.binary.clean (p.imp fun _ _ e => (mem_cycle.mp e).1)
    have e := sh _ _ g.hybrid g.two (N.root::(L ++ v::(M ++ [r]))) rfl (List.getLast?_eq_some_iff.mpr ⟨N.root::(L ++ v::M),by simp⟩) k p
    simp at e
    have := List.length_pos_of_ne_nil pos
    omega
  intro ok a b hb _ L _ hl nd p
  have eq := g.unique hb
  subst b
  obtain (_|⟨x,(_|⟨v,(_|⟨w,(_|⟨z,L⟩)⟩)⟩)⟩) := L
  all_goals try simp;done
  simp only [List.isChain_cons_cons] at p
  have f : N.E x v := (mem_cycle.mp p.1).1
  have k : N.E v w := (mem_cycle.mp p.2.1).1
  have e : N.E w z := (mem_cycle.mp p.2.2.1).1
  obtain ⟨M,hm⟩ := List.getLast?_eq_some_iff.mp
    (show (z::L).getLast? = some r from hl)
  have hr : r ∈ z::L := by rw [hm];simp
  have hd := (List.nodup_cons.mp nd).2
  have nr : v ≠ r := fun t => (List.nodup_cons.mp hd).1
    (List.mem_cons_of_mem _ (t.symm ▸ hr))
  have wr : w ≠ r := fun t => (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (t.symm ▸ hr)
  exfalso
  exact ok ⟨v,f.right,k.not_leaf,f.nonroot g.binary.clean,nr,fun t =>
    wr (g.nontwin f.right k.not_leaf (f.nonroot g.binary.clean) k t e.not_leaf g.hybrid_open)⟩

end
end Network
end ReticulateTargets
