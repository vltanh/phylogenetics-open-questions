module

public import ReticulateTargets.Structural

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {s : Bool}

def Network.plug (T : Network) (x : ℕ) (U : Network) : Network :=
  if x ∈ T.leaves then T.fill x U else T

lemma Network.Link.plug (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (t : B.Display T) (u : H.Display U) : (B.fill x H).Display (T.plug x U) := by
  rw [Network.plug]
  split
  · exact l.display_both b k t u ‹_›
  exact l.display_outer b k t ‹_›

lemma Network.Link.unplug (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    {M : Network} (d : (B.fill x H).Display M) :
    ∃ T U, B.Display T ∧ H.Display U ∧ M = T.plug x U := by
  rcases (l.display_iff b k).mp d with ⟨t,n⟩|⟨P,Q,t,u,m,rfl⟩
  · exact ⟨_,_,t,k.display,by simp [Network.plug,n]⟩
  exact ⟨_,_,t,u,by simp [Network.plug,m]⟩

lemma Network.Link.next_leaf (l : B.Link x H) (n : y ≠ x) (m : y ∈ B.leaves) :
    y ∈ (B.fill x H).leaves := by
  rw [l.leaves]
  exact mem_union_left _ (mem_erase.mpr ⟨n,m⟩)

lemma Network.Link.other_leaf (l : B.Link x H) (t : B.Display T) (u : H.Display U)
    (n : y ≠ x) (m : y ∈ B.leaves) : y ∈ (T.plug x U).leaves ↔ y ∈ T.leaves := by
  rw [Network.plug]
  split
  · rw [(l.display t u ‹_›).leaves,mem_union,mem_erase,and_iff_right n]
    exact or_iff_left (fun h => disjoint_left.mp l.sep (mem_erase.mpr ⟨n,m⟩) (u.leaves h))
  rfl

lemma plug_large (n : T.arcs ≠ ∅) (x : ℕ) (U : Network) : (T.plug x U).arcs ≠ ∅ := by
  rw [Network.plug]
  split
  · exact fun e => n (outer_empty e)
  exact n

lemma Factor.plug_yes (z : Factor B x H S I O) (l : B.Link x H)
    (b : B.Binary) (k : H.Binary) (t : B.Display T) (u : H.Display U)
    (o : Reduced B T O s) (i : x ∈ T.leaves → Reduced H U I true) :
    Reduced (B.fill x H) (T.plug x U) S s := by
  rw [Network.plug]
  split
  · rename_i m
    by_cases e : T.arcs = ∅
    · rw [empty_from_leaf e m,fill_tip,z.only_ok l b k u]
      rw [empty_from_leaf e m,reduced_tip] at o
      exact ⟨by cases s;exact (i m).weaker;exact i m,o⟩
    exact (z.both_ok l b k t u m e s).mpr ⟨o,i m⟩
  exact (z.skip_ok l b k t ‹_› s).mpr o

lemma Factor.plug_need (z : Factor B x H S I O) (l : B.Link x H)
    (b : B.Binary) (k : H.Binary) (t : B.Display T) (u : H.Display U)
    (n : s = true ∨ T.arcs ≠ ∅) (r : Reduced (B.fill x H) (T.plug x U) S s) :
    Reduced B T O s ∧ (x ∈ T.leaves → Reduced H U I true) := by
  rw [Network.plug] at r
  split at r
  · rename_i m
    by_cases e : T.arcs = ∅
    · have hs := n.resolve_right fun f => f e
      subst s
      rw [empty_from_leaf e m,fill_tip,z.only_ok l b k u] at r
      rw [empty_from_leaf e m,reduced_tip]
      exact ⟨r.2,fun _ => r.1⟩
    have p := (z.both_ok l b k t u m e s).mp r
    exact ⟨p.1,fun _ => p.2⟩
  exact ⟨(z.skip_ok l b k t ‹_› s).mp r,fun e => (‹x ∉ T.leaves› e).elim⟩

end
end ReticulateTargets
