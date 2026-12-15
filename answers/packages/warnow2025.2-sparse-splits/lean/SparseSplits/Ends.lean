module
public import SparseSplits.Ring
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

theorem pair_positions {n : ℕ} (hn : 6 ≤ n) (p : ℕ → ℕ) (hp : Layout n p)
    (x y : ℕ) (hx : x < n) (hy : y < n) (ne : x ≠ y)
    (h : stepCut n p {x,y}) : endPair n (p x) (p y) := by
  have xy : p x ≠ p y := fun eq => ne (hp.inj x y hx hy eq)
  have inside (i : ℕ) (hi : i ∈ ({x,y} : Finset ℕ)) : p x = p i ∨ p y = p i := by
    simp at hi
    rcases hi with rfl | rfl <;> simp
  obtain ⟨k,hk,lt,pre | post⟩ := h
  · obtain ⟨a,ha,ea⟩ := hp.onto 1 (by omega)
    have atOne := inside a ((pre a ha (by omega)).mpr (by omega))
    unfold endPair
    by_cases small : k = 1
    · have low (z : ℕ) (hz : z < n) (hs : z ∈ ({x,y} : Finset ℕ)) : p z ≤ 1 := by
        by_cases pos : 0 < p z
        · rw [← small]
          exact (pre z hz pos).mp hs
        omega
      have px := low x hx (by simp)
      have py := low y hy (by simp)
      omega
    · obtain ⟨b,hb,eb⟩ := hp.onto 2 (by omega)
      have atTwo := inside b ((pre b hb (by omega)).mpr (by omega))
      omega
  · obtain ⟨a,ha,ea⟩ := hp.onto (n-1) (by omega)
    have atLast := inside a ((post a ha (by omega)).mpr (by omega))
    unfold endPair
    by_cases small : k = n-2
    · have high (z : ℕ) (hz : z < n) (hs : z ∈ ({x,y} : Finset ℕ)) :
          p z = 0 ∨ p z = n-1 := by
        by_cases pos : 0 < p z
        · have above := (post z hz pos).mp hs
          have below := hp.lt z hz
          omega
        omega
      have px := high x hx (by simp)
      have py := high y hy (by simp)
      omega
    · obtain ⟨b,hb,eb⟩ := hp.onto (n-2) (by omega)
      have atSecond := inside b ((post b hb (by omega)).mpr (by omega))
      omega

private lemma internal {n a b c : ℕ} (hn : 6 ≤ n) (ne : a ≠ c) (left : endPair n a b)
    (right : endPair n b c) : b = 0 ∨ b = 1 ∨ b = n-1 := by
  unfold endPair at *
  omega

private lemma chain {n a b c : ℕ} (hn : 6 ≤ n) (zero : a = 0) (ne : a ≠ c)
    (left : endPair n a b) (right : endPair n b c) :
    (b = 1 ∧ c = 2) ∨ (b = n-1 ∧ c = n-2) := by
  unfold endPair at left right
  omega

theorem anchor_order {n : ℕ} (hn : 6 ≤ n) (p : ℕ → ℕ) (hp : Layout n p)
    (ha : ∀ S ∈ anchors n, stepCut n p S) :
    p 0 = 0 ∧ ((p 1 = 1 ∧ p 2 = 2 ∧ p (n-1) = n-1 ∧ p (n-2) = n-2) ∨
      (p 1 = n-1 ∧ p 2 = n-2 ∧ p (n-1) = 1 ∧ p (n-2) = 2)) := by
  have left := pair_positions hn p hp 0 1 (by omega) (by omega) (by omega)
    (ha _ (by simp [anchors]))
  have left' := pair_positions hn p hp 1 2 (by omega) (by omega) (by omega)
    (ha _ (by simp [anchors]))
  have right := pair_positions hn p hp 0 (n-1) (by omega) (by omega) (by omega)
    (ha _ (by simp [anchors]))
  have right' := pair_positions hn p hp (n-1) (n-2) (by omega) (by omega) (by omega)
    (ha _ (by simp [anchors]))
  have ne : p 1 ≠ p (n-1) := fun eq =>
    (show 1 ≠ n-1 by omega) (hp.inj _ _ (by omega) (by omega) eq)
  have first : p 0 ≠ p 2 := fun eq =>
    (show 0 ≠ 2 by omega) (hp.inj _ _ (by omega) (by omega) eq)
  have last : p 0 ≠ p (n-2) := fun eq =>
    (show 0 ≠ n-2 by omega) (hp.inj _ _ (by omega) (by omega) eq)
  have l := internal hn first left left'
  have r := internal hn last right right'
  have zero : p 0 = 0 := by
    unfold endPair at left right
    omega
  refine ⟨zero,?_⟩
  rcases chain hn zero first left left' with l | l <;>
    rcases chain hn zero last right right' with r | r
  · exact (ne (l.1.trans r.1.symm)).elim
  · exact .inl ⟨l.1,l.2,r⟩
  · exact .inr ⟨l.1,l.2,r⟩
  · exact (ne (l.1.trans r.1.symm)).elim

end SparseSplits
