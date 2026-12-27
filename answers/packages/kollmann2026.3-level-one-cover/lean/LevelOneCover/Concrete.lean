module

public import LevelOneCover.ExampleDefs
public import LevelOneCover.Tables

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

namespace Counter

def fork : Network :=
  ⟨5,{(5,6),(5,7),(6,3),(6,2),(7,8),(7,4),(8,0),(8,1)}⟩

def arm : Network :=
  ⟨5,{(5,3),(5,7),(7,8),(7,4),(8,1),(8,10),(10,0),(10,2)}⟩

def side : Network :=
  ⟨5,{(5,3),(5,7),(7,8),(7,9),(8,1),(8,0),(9,4),(9,2)}⟩

def height (x : ℕ) := if x ≤ 4 then x else 17 - x

def ranked (N : Network) : Bool := decide (
  N.inDegree N.root = 0 ∧ N.outDegree N.root = 2 ∧
  (∀ e ∈ N.arcs, height e.2 < height e.1) ∧
  (∀ v ∈ N.nodes, v ≠ N.root →
    (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 2 ∧ N.outDegree v = 1)))

lemma ranked_binary (t : ranked N) : N.Binary := by
  obtain ⟨h,d,u,k⟩ := of_decide_eq_true t
  have lt {v w : ℕ} (p : N.Before v w) : height w < height v := by
    induction p with
    | single e => exact u _ e
    | tail _ e ih => exact lt_trans (u _ e) ih
  exact ⟨h,.inl d,fun v p => (lt_irrefl _ (lt p)),k⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

lemma graph : stack.Binary := ranked_binary (by decide +kernel)
lemma fork_tree : fork.Tree := ⟨ranked_binary (by decide +kernel),by decide +kernel⟩
lemma arm_tree : arm.Tree := ⟨ranked_binary (by decide +kernel),by decide +kernel⟩
lemma side_tree : side.Tree := ⟨ranked_binary (by decide +kernel),by decide +kernel⟩

def same (N T : Network) : Bool := decide (N.root = T.root ∧ N.arcs = T.arcs)

lemma same_iff : same N T ↔ N = T := by
  rw [same,decide_eq_true_eq]
  exact ⟨fun q => Network.ext q.1 q.2,by rintro rfl;exact ⟨rfl,rfl⟩⟩

lemma full : ∀ A ∈ stack.routings, stack.readout A stack.leaves = fork ∨
    stack.readout A stack.leaves = arm ∨ stack.readout A stack.leaves = side := by
  simp only [←same_iff]
  decide +kernel

lemma left_step : (stack.play (2,4)).play (2,0) = fork := by rw [←same_iff]; decide +kernel

lemma right_step : (stack.play (2,4)).play (2,3) = arm := by rw [←same_iff]; decide +kernel

lemma start_arcs : (2,4) ∈ stack.plays ∧ (2,0) ∈ (stack.play (2,4)).plays ∧
    (2,3) ∈ (stack.play (2,4)).plays := by decide +kernel

lemma quartet_shown : stack.Displays quartet := by
  let A := (stack.arcs.erase (10,11)).erase (11,12)
  have a : A ∈ stack.routings := by decide +kernel
  have q := (routing_iff graph.phylo).mp a
  have d : quartet.leaves ⊆ stack.leaves := by decide +kernel
  have n : quartet.leaves.Nonempty := by decide +kernel
  have t := (q.tree graph.phylo d n).1
  have e : stack.readout A quartet.leaves = quartet := by rw [←same_iff]; decide +kernel
  rw [q.read graph.phylo d n] at e
  rw [e] at t
  exact t.displays graph

lemma bad : ¬CommonMinimal stack quartet := by
  have a : stack.arcs.card ≤ 14 := by decide +kernel
  have f : pairTest 14 stack quartet = false := by decide +kernel
  rw [←test_iff graph quartet_shown.1.1 a,f]
  simp

lemma without_first : side.table {1,2,3} = arm.table {1,2,3} := by decide +kernel
lemma without_second : side.table {0,2,3} = arm.table {0,2,3} := by decide +kernel
lemma without_third : side.table {0,1,3,4} = fork.table {0,1,3,4} := by decide +kernel
lemma without_fourth : side.table {0,1,2} = fork.table {0,1,2} := by decide +kernel
lemma without_fifth : side.table {0,1,2,3} = quartet.table {0,1,2,3} := by decide +kernel

end Counter

end
end LevelOneCover
