module

public import CuttableEncoding.Trivalent
public import CuttableEncoding.ChainRun

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Switch

open Vertex

variable {h s : ℕ} (F : Frame h s) (choice : Bool)

open ChainFamily

def family : Data (Address h) s (grove F choice) where
  port := port
  leaf := leaf
  prev := prev F
  next := next F
  port_inj _ _ _ e := (port.inj e).2
  port_leaf _ _ := by simp
  prev_succ _ t ht := by simp [prev]
  next_succ _ t ht := by simp [next,ht]
  port_adj := port_adj F choice
  leaf_adj := leaf_adj F choice

lemma peak_lower (b : Bool) {v : Vertex h s} (e : (grove F choice).Adj (peak b) v)
    (bound : rank v ≤ 0) : v = peak (!b) := by
  rcases e with rfl|rfl|rfl
  · rfl
  · simp [root,rank] at bound
  simp [root,rank] at bound

lemma node_lower (r : Bool) (a : Hub) (w : Node h) {v : Vertex h s}
    (e : (grove F choice).Adj (node r a w) v) (bound : rank v ≤ w.val.length+1) :
    v = over choice r a w := by
  rcases e with rfl|rfl|rfl
  · rfl
  · rw [rank_child] at bound
    omega
  rw [rank_child] at bound
  omega

lemma cycle_port : Meets (grove F choice) (family F choice) := by
  intro m c h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => rank (c i))
    Finset.univ_nonempty
  have p := cycle_prev h i
  have n := cycle_next h i
  have hp : rank (c (i-1)) ≤ rank (c i) := hi _ (Finset.mem_univ _)
  have hn : rank (c (i+1)) ≤ rank (c i) := hi _ (Finset.mem_univ _)
  cases e : c i with
  | leaf t j => exact (cycle_not_leaf (family F choice) h i t j e).elim
  | port t j => exact ⟨t,j,i,e⟩
  | peak b =>
    rw [e] at p n hp hn
    exact (cycle_ne i ((peak_lower F choice b p hp).trans (peak_lower F choice b n hn).symm)).elim
  | node r a w =>
    rw [e] at p n hp hn
    exact (cycle_ne i ((node_lower F choice _ _ _ p hp).trans
      (node_lower F choice _ _ _ n hn).symm)).elim

lemma cuttable (q : ℕ) (bound : q ≤ s+2) : Cuttable (grove F choice).Adj q :=
  all_cuttable (family F choice) q bound (cycle_port F choice)

end Switch

end CuttableEncodingProof
