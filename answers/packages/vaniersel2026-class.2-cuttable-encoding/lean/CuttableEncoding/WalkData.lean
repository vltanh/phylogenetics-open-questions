module

public import CuttableEncoding.KernelDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open scoped BigOperators

variable {V W I : Type}

noncomputable section

open Classical

def edge (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

def count (G : SimpleGraph V) [Fintype V] (x y : V) : ℕ → ℕ
  | 0 => if x = y then 1 else 0
  | n+1 => ∑ z, edge G x z * count G z y n

variable {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]

lemma count_equiv (e : V ≃ W) (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b))
    (x y : V) (n : ℕ) : count G x y n = count H (e x) (e y) n := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    rw [count,count]
    exact Fintype.sum_equiv e _ _ (by intro z; simp [ih,edge,h])

lemma count_last (x y : V) (n : ℕ) :
    count G x y (n+1) = ∑ z, count G x z n * edge G z y := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    simp only [ih]
    simp only [count,Finset.sum_mul,Finset.mul_sum,Nat.mul_assoc]
    rw [Finset.sum_comm]

lemma count_sym (G : SimpleGraph V) (x y : V) (n : ℕ) :
    count G x y n = count G y x n := by
  induction n generalizing x with
  | zero => simp [count,eq_comm]
  | succ n ih =>
    rw [count,count_last]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [ih,Nat.mul_comm]
    simp [edge,adj_comm]

lemma count_pos (x y : V) (n : ℕ) :
    0 < count G x y n ↔ ∃ p : G.Walk x y, p.length = n := by
  induction n generalizing x with
  | zero =>
    constructor
    · simp only [count]
      split
      · intro _
        subst x
        exact ⟨.nil,rfl⟩
      simp
    rintro ⟨p,h⟩
    cases p <;> simp [count] at h ⊢
  | succ n ih =>
    rw [count,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨z,_,h⟩
      have he : 0 < edge G x z := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
      have hp : 0 < count G z y n := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
      obtain ⟨p,ep⟩ := (ih z).mp hp
      have a : G.Adj x z := by
        unfold edge at he
        split at he
        · assumption
        omega
      exact ⟨.cons a p,by simp [ep]⟩
    rintro ⟨p,h⟩
    cases p with
    | nil => simp at h
    | @cons a b c e q =>
      refine ⟨b,Finset.mem_univ _,Nat.mul_pos (by simp [edge,e]) ((ih _).mpr ⟨q,?_⟩)⟩
      simpa using h

lemma pos_dist (x y : V) (h : G.Reachable x y) : 0 < count G x y (G.dist x y) :=
  (count_pos _ _ _).mpr h.exists_walk_length_eq_dist

lemma count_bound {x y : V} {n : ℕ} (h : 0 < count G x y n) : G.edist x y ≤ n := by
  obtain ⟨p,rfl⟩ := (count_pos _ _ _).mp h
  exact edist_le p

lemma count_dist_le {x y : V} {u v : W} (h : ∀ n, count G x y n = count H u v n) :
    H.edist u v ≤ G.edist x y := by
  by_cases hr : G.Reachable x y
  · rw [← hr.coe_dist_eq_edist]
    exact count_bound (by rw [←h]; exact pos_dist x y hr)
  rw [edist_eq_top_of_not_reachable hr]
  exact le_top

lemma count_dist {x y : V} {u v : W} (h : ∀ n, count G x y n = count H u v n) :
    G.edist x y = H.edist u v :=
  le_antisymm (count_dist_le (fun n => (h n).symm)) (count_dist_le h)

end

end Probe

end CuttableEncodingProof
