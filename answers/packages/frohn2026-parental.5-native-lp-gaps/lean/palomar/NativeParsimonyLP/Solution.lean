module

public import NativeParsimonyLP.Main

set_option autoImplicit false

public section

namespace NativeParsimonyLPChallenge

open NativeParsimonyLP

theorem unrestricted_zero_gap :
    zeroExample.Binary ∧ PPSValue zeroExample binaryStates zeroLabel false 0 ∧
    SPSValue zeroExample binaryStates zeroLabel false 0 ∧
    PPSValue zeroExample binaryStates zeroLabel true 1 ∧
    SPSValue zeroExample binaryStates zeroLabel true 1 := by
  exact NativeParsimonyLP.unrestricted_zero_gap

theorem pps_leaf_gadget_bound (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (p : PPS) (hp : p.feasible N S label false) (u v h leaf s : ℕ) (M : ℚ)
    (hdiff : u ≠ v) (hparents : N.parents h = {u, v})
    (hinternal : h ∈ N.internal.erase N.root) (hout : (h, leaf) ∈ N.arcs)
    (hleaf : leaf ∈ N.leaves) (hlabel : label leaf = s) (hs : s ∈ S)
    (hu : p.a u s ≤ M) (hv : p.a v s ≤ M) :
    max 0 (1 - 2 * M) ≤ p.change h s + p.leafChange leaf := by
  exact NativeParsimonyLP.pps_leaf_gadget_bound N S label p hp u v h leaf s M hdiff hparents hinternal hout hleaf hlabel hs hu hv

theorem sps_leaf_gadget_bound (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (p : SPS) (hp : p.feasible N S label false) (u v h leaf s : ℕ) (M : ℚ)
    (hdiff : u ≠ v) (hparents : N.parents h = {u, v})
    (hretic : h ∈ N.reticulations) (he : (u,h) ∈ N.arcs) (hf : (v,h) ∈ N.arcs)
    (hout : (h,leaf) ∈ N.arcs) (hleaf : leaf ∈ N.leaves) (htree : leaf ∉ N.reticulations)
    (hlabel : label leaf = s) (hs : s ∈ S) (hu : p.x u s ≤ M) (hv : p.x v s ≤ M) :
    1/2 - M ≤ p.change (u,h) + p.change (v,h) + p.change (h,leaf) := by
  exact NativeParsimonyLP.sps_leaf_gadget_bound N S label p hp u v h leaf s M hdiff hparents hretic he hf hout hleaf htree hlabel hs hu hv

end NativeParsimonyLPChallenge
