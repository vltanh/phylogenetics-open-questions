module

public import BlockCover.Transport

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {s : Bool}

def Network.plug (T : Network) (x : ℕ) (U : Network) : Network :=
  if x ∈ T.leaves then T.fill x U else T

lemma Network.Link.plug (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (t : B.TreeDisplay T) (u : H.TreeDisplay U) : (B.fill x H).TreeDisplay (T.plug x U) := by
  rw [Network.plug]
  split
  · exact l.both b k t u ‹_›
  exact l.outer b k t ‹_›

lemma Network.Link.unplug (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    {M : Network} (d : (B.fill x H).TreeDisplay M) :
    ∃ T U, B.TreeDisplay T ∧ H.TreeDisplay U ∧ M = T.plug x U := by
  rcases (l.tree_display b k).mp d with ⟨t,n⟩|⟨P,Q,t,u,m,rfl⟩
  · obtain ⟨U,u⟩ := exists_display k
    exact ⟨_,_,t,u,by simp [Network.plug,n]⟩
  exact ⟨_,_,t,u,by simp [Network.plug,m]⟩

lemma Network.Link.next_leaf (l : B.Link x H) (n : y ≠ x) (m : y ∈ B.leaves) :
    y ∈ (B.fill x H).leaves := by
  rw [l.leaves]
  exact mem_union_left _ (mem_erase.mpr ⟨n,m⟩)

lemma Network.Link.other_leaf (l : B.Link x H) (t : B.TreeDisplay T) (u : H.TreeDisplay U)
    (n : y ≠ x) (m : y ∈ B.leaves) : y ∈ (T.plug x U).leaves ↔ y ∈ T.leaves := by
  rw [Network.plug]
  split
  · rw [(l.display t.display u.display ‹_›).leaves,mem_union,mem_erase,and_iff_right n]
    exact or_iff_left (fun h => disjoint_left.mp l.sep (mem_erase.mpr ⟨n,m⟩) (u.leaves h))
  rfl

lemma plug_large (n : T.arcs ≠ ∅) (x : ℕ) (U : Network) : (T.plug x U).arcs ≠ ∅ := by
  rw [Network.plug]
  split
  · exact fun e => n (outer_empty e)
  exact n

lemma Factor.plug_yes (z : Factor B x H S I O) (l : B.Link x H)
    (b : B.Binary) (k : H.Binary) (t : B.TreeDisplay T) (u : H.TreeDisplay U)
    (o : Reduced B T O s) (i : x ∈ T.leaves → Reduced H U I true) :
    Reduced (B.fill x H) (T.plug x U) S s := by
  rw [Network.plug]
  split
  · rename_i m
    by_cases e : T.arcs = ∅
    · rw [empty_from_leaf e m,fill_tip,z.only_ok l b k u.display]
      rw [empty_from_leaf e m,reduced_tip] at o
      exact ⟨by cases s;exact (i m).weaker;exact i m,o⟩
    exact (z.both_ok l b k t.display u.display m e s).mpr ⟨o,i m⟩
  exact (z.skip_ok l b k t.display ‹_› s).mpr o

lemma Factor.plug_need (z : Factor B x H S I O) (l : B.Link x H)
    (b : B.Binary) (k : H.Binary) (t : B.TreeDisplay T) (u : H.TreeDisplay U)
    (n : s = true ∨ T.arcs ≠ ∅) (r : Reduced (B.fill x H) (T.plug x U) S s) :
    Reduced B T O s ∧ (x ∈ T.leaves → Reduced H U I true) := by
  rw [Network.plug] at r
  split at r
  · rename_i m
    by_cases e : T.arcs = ∅
    · have hs := n.resolve_right fun f => f e
      subst s
      rw [empty_from_leaf e m,fill_tip,z.only_ok l b k u.display] at r
      rw [empty_from_leaf e m,reduced_tip]
      exact ⟨r.2,fun _ => r.1⟩
    have p := (z.both_ok l b k t.display u.display m e s).mp r
    exact ⟨p.1,fun _ => p.2⟩
  exact ⟨(z.skip_ok l b k t.display ‹_› s).mp r,fun e => (‹x ∉ T.leaves› e).elim⟩

end
end BlockCover
