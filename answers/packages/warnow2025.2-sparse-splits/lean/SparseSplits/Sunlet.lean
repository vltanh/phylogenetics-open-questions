module
public import SparseSplits.Order
public import SparseSplits.Ends
public import SparseSplits.Facts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

theorem sunlet {n : ℕ} (hn : 6 ≤ n) : identifies n (certificate n) := by
  refine ⟨(certificateFacts n hn).2.1,?_⟩
  intro p hp h
  obtain ⟨h0,⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩⟩ := anchor_order hn p hp
    (fun S hs => h S (mem_union_left _ hs))
  · exact Or.inl (forward hn hp h0 h1 h2 h3 h4 h)
  refine Or.inr ⟨h0,?_⟩
  let q (x : ℕ) := if p x = 0 then 0 else n-p x
  have hq : Layout n q := by
    constructor
    · intro x hx
      unfold q
      split <;> omega
    · intro x y hx hy eq
      have := hp.lt x hx
      have := hp.lt y hy
      apply hp.inj _ _ hx hy
      unfold q at eq
      split_ifs at eq <;> omega
    · intro x hx
      by_cases hz : x = 0
      · exact ⟨0,by omega,by simp [q,h0,hz]⟩
      obtain ⟨y,hy,e⟩ := hp.onto (n-x) (by omega)
      exact ⟨y,hy,by unfold q; split <;> omega⟩
  have cuts : ∀ S ∈ certificate n, stepCut n q S := by
    intro S hS
    obtain ⟨k,l,r,c⟩ := h S hS
    refine ⟨n-k-1,by omega,by omega,?_⟩
    have rev (x : ℕ) (hx : x < n) (pos : 0 < q x) :
        0 < p x ∧ q x = n-p x := by
      unfold q at *
      split_ifs at * <;> omega
    rcases c with a|a
    · refine Or.inr fun x hx pos => ?_
      obtain ⟨l',e⟩ := rev x hx pos
      rw [a x hx l',e]
      omega
    · refine Or.inl fun x hx pos => ?_
      obtain ⟨l',e⟩ := rev x hx pos
      rw [a x hx l',e]
      omega
  have eq := forward hn hq (by simp [q,h0]) (by unfold q; split <;> omega)
    (by unfold q; split <;> omega) (by unfold q; split <;> omega)
    (by unfold q; split <;> omega) cuts
  intro x pos hx
  have e := eq x hx
  unfold q at e
  split at e <;> omega

end SparseSplits
