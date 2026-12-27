module

public import CuttableEncoding.ChainRun

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Wheel

open ChainFamily

def family (s : ℕ) (choice : Bool) : Data (Fin 4) s (wheel s choice) where
  port := port
  leaf := leaf
  prev := prev
  next := next
  port_inj _ _ _ e := (port.inj e).2
  port_leaf _ _ := by simp
  prev_succ _ t ht := by simp [prev]
  next_succ _ t ht := by simp [next,ht]
  port_adj := port_adj choice
  leaf_adj := leaf_adj choice

lemma cycle_port (s : ℕ) (choice : Bool) : Meets (wheel s choice) (family s choice) := by
  intro m c h
  cases e : c 0 with
  | leaf a t => exact (cycle_not_leaf (family s choice) h 0 a t e).elim
  | port a t => exact ⟨a,t,0,e⟩
  | hub a =>
    have p := cycle_prev h 0
    have n := cycle_next h 0
    rw [e,hub_adj] at p n
    rcases p with p|p|p
    · exact ⟨_,_,_,p⟩
    · exact ⟨_,_,_,p⟩
    rcases n with n|n|n
    · exact ⟨_,_,_,n⟩
    · exact ⟨_,_,_,n⟩
    exact (cycle_ne 0 (p.trans n.symm)).elim

lemma wheel_cuttable (s q : ℕ) (bound : q ≤ s+2) (choice : Bool) :
    Cuttable (wheel s choice).Adj q :=
  all_cuttable (family s choice) q bound (cycle_port s choice)

end Wheel

end CuttableEncodingProof
