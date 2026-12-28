module

public import LevelOneCover.Counter
public import LevelOneCover.Realize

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

def valid (N : Network) : Bool := decide (
  N.inDegree N.root = 0 ∧
  (∀ e ∈ N.arcs, height e.2 < height e.1) ∧
  (∀ v ∈ N.nodes, (v ≠ N.root → (N.parents v).Nonempty) ∧
    (N.outDegree v = 1 ↔ 2 ≤ N.inDegree v)))

lemma valid_phylo (a : valid N) : N.Phylo := by
  obtain ⟨d,t,u⟩ := of_decide_eq_true a
  have lt {v w : ℕ} (p : N.Before v w) : height w < height v := by
    induction p with
    | single e => exact t _ e
    | tail _ e ih => exact lt_trans (t _ e) ih
  have c : N.Clean := ⟨indeg_zero.mp d,fun _ p => lt_irrefl _ (lt p)⟩
  refine phylo_of_degrees (c.rooted ?_) (fun _ m => (u _ m).2)
  intro v m n
  obtain ⟨w,p⟩ := (u _ m).1 n
  exact ⟨w,mem_parents.mp p⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

lemma fan_phylo : fan.Phylo := valid_phylo (by decide +kernel)

lemma fan_orchard : ∃ S, Row false fan S := by
  have a : fan.arcs.card ≤ 10 := by decide +kernel
  have c : reachTest false 10 fan (tip 0) := by decide +kernel
  obtain ⟨S,s,_⟩ := (fan_phylo.test a).mp c
  exact ⟨S,s⟩


def escapes (b : Bool) : ℕ → Network → Network → Bool
  | 0, N, T => decide (T.leaves ⊆ N.leaves)
  | k+1, N, T => decide (T.leaves ⊆ N.leaves ∧
      (N.arcs = ∅ ∨ ∃ p ∈ options b N, escapes b k (advance b N p) (advance b T p)))

lemma aligned_escapes {b : Bool} (h : N.Phylo) (t : T.Phylo)
    (a : Aligned b N T) (k : ℕ) : escapes b k N T := by
  induction k generalizing N T with
  | zero => rw [escapes,decide_eq_true_eq]; exact a.sub h t
  | succ k ih =>
    rw [escapes,decide_eq_true_eq]
    refine ⟨a.sub h t,or_iff_not_imp_left.mpr fun n => ?_⟩
    obtain ⟨p,e,s,q⟩ := a.peek h n
    exact ⟨_,options_iff.mpr ⟨e,s⟩,ih (h.play b p) (t.play b p) q⟩

def triple : Network := ⟨6,{(6,0),(6,7),(7,1),(7,2)}⟩

lemma blocked : escapes false 4 fan triple = false := by decide +kernel

lemma fan_infinite : ¬FiniteOrchardCover false fan := by
  let A := fan.arcs.erase (5,9)
  let Y : Finset ℕ := {0,1,2}
  have s : A ∈ fan.routings := by decide +kernel
  have q := (routing_iff fan_phylo).mp s
  have u : Y ⊆ fan.leaves := by decide +kernel
  have k : Y.Nonempty := by decide +kernel
  have d : fan.readout A Y = triple := by rw [←same_iff];decide +kernel
  have m := (q.tree fan_phylo u k).1
  rw [q.read fan_phylo u k] at d
  rw [d] at m
  intro f
  have z := fan_phylo.all.mp (fan_phylo.shows_cover.mp f) _ m
  have a := aligned_escapes fan_phylo (fan_phylo.display m.display) z 4
  rw [blocked] at a
  contradiction

lemma fan_finite : FiniteOrchardCover true fan := by
  have z : ∀ A ∈ fan.routings, ∃ p ∈ options true fan,
      same (advance true fan p) (fan.readout A fan.leaves) := by decide +kernel
  apply fan_phylo.realize
  intro A m
  obtain ⟨p,t,e⟩ := z A m
  obtain ⟨_,s⟩ := options_iff.mp t
  exact ⟨[p],by rw [effective];exact ⟨s.changes fan_phylo,trivial⟩,same_iff.mp e⟩

end Counter

end
end LevelOneCover
