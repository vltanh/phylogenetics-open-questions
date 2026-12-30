module

public import AllLevelsAPX.LadderTable

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

namespace Ladder

def five : Finset ℕ := {0,3,16,18,20}

theorem pentagon : block (frame 1).toGraph five := by
  have h : adj (frame 1).toGraph 0 16 := Or.inl (by change (0,16) ∈ (frame 1).arcs;decide)
  have pair := edge_pair (frame_endpoints h).1 (frame_endpoints h).2 (by decide) h
  have e : adj (frame 1).toGraph 16 18 := Or.inl (by change (16,18) ∈ (frame 1).arcs;decide)
  have f : adj (frame 1).toGraph 18 3 := Or.inl (by change (18,3) ∈ (frame 1).arcs;decide)
  have g : adj (frame 1).toGraph 3 20 := Or.inr (by change (20,3) ∈ (frame 1).arcs;decide)
  have j : adj (frame 1).toGraph 20 0 := Or.inr (by change (0,20) ∈ (frame 1).arcs;decide)
  have st := chain_start (B := {0,16}) e (by decide)
  have r := (st.advance f (by decide) (by decide)).advance g (by decide) (by decide)
  have ans := ear_block pair r (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self ..)
    (by decide) e.flip j
  convert ans using 1
  decide

def lowDepth (v : ℕ) := if v = 3 then 22 else v

set_option maxRecDepth 3000 in
theorem small : Table (frame 1) 4 1 five {3} {17,19,21,23} lowDepth := by
  refine ⟨pentagon,by decide,by decide,by decide,?_,by decide,by decide,by decide,by decide,
    by decide,rfl,?_,?_⟩
  · rw [disjoint_left]; decide
  · intro v hv
    simp only [five,mem_union,mem_insert,mem_singleton] at hv
    rcases hv with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;> decide
  · intro v hv
    simp only [five,mem_union,mem_insert,mem_singleton] at hv
    rcases hv with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;> decide

theorem shape_one : FrameShape 1 := by
  have e : (frame 1).toGraph.rel 20 3 := by change (20,3) ∈ (frame 1).arcs;decide
  obtain ⟨S,sw,edge⟩ := switching_through small.dag e
  have p : Rail (frame 1) 3 23 :=
    .single ⟨by change (3,23) ∈ (frame 1).arcs;decide, by decide⟩
  exact ⟨small.valid (by decide),five,small.core,20,by decide,by decide,
    by change (20,21) ∈ (frame 1).arcs;decide,S,sw,.head edge (p.on_switch small.dag sw)⟩

end Ladder

theorem frame_shape (k : ℕ) (hk : 1 ≤ k) : FrameShape k := by
  by_cases eq : k = 1
  · subst k; exact Ladder.shape_one
  · exact Ladder.shape (by omega)

theorem pattern_active (k : ℕ) (hk : 1 ≤ k) : Active k :=
  active_frame k hk (frame_shape k hk).1

theorem expansion_exists (k : ℕ) (hk : 1 ≤ k) : Expands k :=
  frame_expands k hk (frame_shape k hk)

end AllLevelsAPX
