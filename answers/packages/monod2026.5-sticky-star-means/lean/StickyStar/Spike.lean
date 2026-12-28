module

public import StickyStar.Orbit
public import StickyStar.SpikeDefs

@[expose] public section
namespace StickyStar
open Finset

variable {X : Type*} [DecidableEq X]

theorem spike_symm (a b : X) (t : ℝ) : Symmetric (spike a b t) := by
  intro i j
  simp only [spike]
  split_ifs <;> grind

theorem spike_clock (a b : X) : Ultrametric (spike a b (-1)) := by
  refine ⟨spike_symm a b (-1),?_⟩
  intro x y z h g e
  simp only [spike,max_def]
  split_ifs <;> grind

private theorem spare (a b c d : X) (t : Frame X) :
    ∃ i j, i ≠ j ∧ (∀ s, spike a b s i j = 0) ∧ ∀ s, spike c d s i j = 0 := by
  let x := t 0
  let y := t 1
  let z := t 2
  obtain ⟨xy,xz,yz⟩ : Active x y z := frame_active t
  have h : ∃ i j, i ≠ j ∧ ¬((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∧
      ¬((i=c ∧ j=d) ∨ (i=d ∧ j=c)) := by
    by_contra no
    have both (i j : X) (hij : i ≠ j) :
        ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ∨ ((i=c ∧ j=d) ∨ (i=d ∧ j=c)) := by
      by_contra h
      exact no ⟨i,j,hij,not_or.mp h⟩
    rcases both x y xy with h₁|h₁ <;>
      rcases both x z xz with h₂|h₂ <;>
      rcases both y z yz with h₃|h₃ <;> grind
  obtain ⟨i,j,ne,p,q⟩ := h
  exact ⟨i,j,ne,fun s => by simp [spike,p],fun s => by simp [spike,q]⟩

variable [Fintype X] [Nontrivial X]

private theorem extent (w : Array X) (s t : ℝ)
    (all : ∀ i j, i ≠ j → s ≤ w i j ∧ w i j ≤ t)
    (lo : ∃ i j, i ≠ j ∧ w i j = s) (hi : ∃ i j, i ≠ j ∧ w i j = t) :
    oscillation w = t - s := by
  obtain ⟨a,b,ne,u⟩ := lo
  obtain ⟨c,d,ne',v⟩ := hi
  have e := difference_le_oscillation w ne' ne
  rw [u,v] at e
  apply le_antisymm _ e
  exact sub_le_sub (fmax_le _ t fun p => (all _ _ p.2).2)
    (le_fmin _ s fun p => (all _ _ p.2).1)

theorem spike_size (u : Frame X) (a b : X) (ne : a ≠ b) (s : ℝ) (h : 0 ≤ s) :
    oscillation (spike a b s) = s ∧ oscillation (spike a b (-1)) = 1 := by
  obtain ⟨i,j,k,r,_⟩ := spare a b a b u
  constructor
  · simpa using extent (spike a b s) 0 s
      (by intro x y _; unfold spike; split <;> simp [h])
      ⟨i,j,k,r _⟩ ⟨a,b,ne,by simp [spike]⟩
  · simpa using extent (spike a b (-1)) (-1) 0
      (by intro x y _; unfold spike; split <;> norm_num)
      ⟨a,b,ne,by simp [spike]⟩ ⟨i,j,k,r _⟩

theorem spike_loss (u : Frame X) (a b c d : X) (ne : a ≠ b) (ne' : c ≠ d)
    (s : ℝ) (h : 0 ≤ s) (g : s ≤ 1) :
    (distance (spike a b s) (spike c d (-1)))^2 =
      1 + (2*s+s^2) * ((if c=a ∧ d=b then (1:ℝ) else 0) + (if c=b ∧ d=a then 1 else 0)) := by
  obtain ⟨i,j,k,p,q⟩ := spare a b c d u
  let w := fun x y => spike a b s x y - spike c d (-1) x y
  have lo : ∃ i j, i ≠ j ∧ w i j = 0 := ⟨i,j,k,by simp only [w,p,q,sub_zero]⟩
  change (oscillation w)^2 = _
  by_cases agree : (c=a ∧ d=b) ∨ (c=b ∧ d=a)
  · have e := extent w 0 (1+s) (by intro x y _; unfold w spike; split_ifs <;> constructor <;> linarith)
      lo ⟨c,d,ne',by simp [w,spike,agree];ring⟩
    rw [e]
    rcases agree with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ne,ne.symm] <;> ring
  · have e := extent w 0 1 (by intro x y _; unfold w spike; split_ifs <;> grind)
      lo ⟨c,d,ne',by simp [w,spike,agree]⟩
    rw [e]
    simp [not_or.mp agree |>.1, not_or.mp agree |>.2]

end StickyStar
