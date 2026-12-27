module

public import CuttableEncoding.Reroute

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V X : Type} {a b c : V} {G J : SimpleGraph V}

lemma weight_cons (f : V → V → ℕ) (e : G.Adj a b) (p : G.Walk b c) :
    PathWeight f (SimpleGraph.Walk.cons e p).support = f a b + PathWeight f p.support := by
  rw [SimpleGraph.Walk.support_cons]
  cases p <;> simp [PathWeight]

lemma unit_weight (p : G.Walk a b) : PathWeight G.dist p.support = p.length := by
  induction p with
  | nil => simp [PathWeight]
  | @cons x y z e p ih =>
    rw [weight_cons,SimpleGraph.dist_eq_one_iff_adj.mpr e,ih,SimpleGraph.Walk.length_cons,add_comm]

lemma metric_lower (h : ∀ v w, G.Reachable v w) (p : J.Walk a b) :
    G.dist a b ≤ PathWeight G.dist p.support := by
  induction p with
  | nil => simp [PathWeight]
  | @cons x y z e p ih =>
    rw [weight_cons]
    exact ((h x y).dist_triangle_left z).trans (Nat.add_le_add_left ih _)

lemma weighted_extension (label : X ↪ V) (h : Connected G.Adj)
    (sub : ∀ a b, G.Adj a b → J.Adj a b) :
    HasWeightedMetric J.Adj label G.dist (fun x y => G.dist (label x) (label y)) := by
  have conn (x y : V) : G.Reachable x y := reach_iff.mp (h x y)
  refine ⟨fun _ _ => SimpleGraph.dist_comm,fun x y e => Nat.pos_of_ne_zero
    (fun eq => e.ne ((conn x y).dist_eq_zero_iff.mp eq)),fun x y => ⟨?_,?_⟩⟩
  · obtain ⟨p,eq⟩ := (conn (label x) (label y)).exists_walk_length_eq_dist
    obtain ⟨ha,hb,hp⟩ := list_walk p
    exact ⟨p.support,⟨ha,hb,hp.imp sub⟩,(unit_weight p).trans eq⟩
  intro w hw
  obtain ⟨p,rfl⟩ := sg_walk hw
  exact metric_lower conn p

namespace Wheel

lemma different (s : ℕ) :
    ¬ SameCore (wheel s false).Adj (wheel s true).Adj (label s) (label s) := by
  rintro ⟨f,ef,hf⟩
  have fixLeaf (a : Fin 4) (i : Fin (s+2)) : f (leaf a i) = leaf a i := hf (a,i)
  have fixPort (a : Fin 4) (i : Fin (s+2)) : f (port a i) = port a i := by
    have h := (ef (leaf a i) (port a i)).mp ((leaf_adj _ _ _ _).mpr rfl)
    rw [fixLeaf] at h
    exact (leaf_adj _ _ _ _).mp h
  have fixHub (a : Fin 4) : f (hub a) = hub a := by
    have h := (ef (port a 0) (hub a)).mp (Or.inl (Or.inl ⟨rfl,rfl⟩))
    rw [fixPort,port_adj,prev,next] at h
    have hi : (0 : Fin (s+2)).val+1 < s+2 := by simp
    rw [dite_eq_left (show (0 : Fin (s+2)).val = 0 from rfl),dite_eq_left hi] at h
    rcases h with h|h|h
    · have he := f.injective (h.trans (fixLeaf _ _).symm)
      contradiction
    · exact h
    · have he := f.injective (h.trans (fixPort _ _).symm)
      contradiction
  have h := (ef (hub 0) (hub 1)).mp (Or.inr rfl)
  rw [fixHub,fixHub] at h
  exact (show ¬(False ∨ (1 : Fin 4) = mate true 0) by decide) h

end Wheel

end CuttableEncodingProof
