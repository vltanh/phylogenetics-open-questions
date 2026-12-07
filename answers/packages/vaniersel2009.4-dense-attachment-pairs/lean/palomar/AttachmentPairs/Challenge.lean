module

public import AttachmentPairs.Defs

@[expose] public noncomputable section

set_option autoImplicit false

namespace AttachmentPairs

open scoped Classical BigOperators

theorem attachment_union (N : Network) (p q h x : Nat) (i : Fin 3) (f : Fin 3 → Nat)
    (root : N.root ∈ N.vertices)
    (ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices)
    (hp : p ∈ N.vertices) (hq : q ∈ N.vertices)
    (hh : h ∉ N.vertices) (hx : x ∉ N.vertices) (hd : h ≠ x)
    (ho : ∀ j, j ≠ i → f j ∈ N.vertices) :
    displayAt (linkProbes N p q h x) (Function.update f i x) ↔
      displayAt N (Function.update f i p) ∨ displayAt N (Function.update f i q) := by
  sorry

theorem corners_four_updates (lo₁ hi₁ lo₂ hi₂ row col : Nat) (weight : ℤ) :
    corners lo₁ hi₁ lo₂ hi₂ weight row col =
      weight * impulse lo₁ row * impulse lo₂ col - weight * impulse lo₁ row * impulse hi₂ col -
      weight * impulse hi₁ row * impulse lo₂ col + weight * impulse hi₁ row * impulse hi₂ col := by
  sorry

theorem rectangle_prefix (lo₁ hi₁ lo₂ hi₂ i j : Nat) (weight : ℤ)
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) :
    prefixSum (corners lo₁ hi₁ lo₂ hi₂ weight) i j =
      weight * intervalIndicator lo₁ hi₁ i * intervalIndicator lo₂ hi₂ j := by
  sorry

theorem sum_rectangle_prefix {ι : Type} (indices : Finset ι) (rect : ι → Rectangle)
    (i j : Nat)
    (bounds : ∀ t ∈ indices, (rect t).firstLo ≤ (rect t).firstHi ∧
      (rect t).secondLo ≤ (rect t).secondHi) :
    prefixSum (fun r c => ∑ t ∈ indices, (rect t).corners r c) i j =
      ∑ t ∈ indices, (rect t).atPair i j := by
  sorry

theorem component_runs (parts : List (List Bool))
    (bound : ∀ xs ∈ parts, runs false xs ≤ 1) :
    runs false parts.flatten ≤ parts.length := by
  sorry

end AttachmentPairs
