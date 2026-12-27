module

public import CoopVerify.HubDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

/-- Interval colors on ordered copies of a boundary pair. -/
lemma noOpposite {ι : Type} [LinearOrder ι] (n : ℕ) (c : ℕ → Bool)
    (arc : ArcBits n c) (L R : ι → ℕ) (l : Monotone L) (r : Monotone R)
    (sep : ∀ i j, L i ≤ R j) (endpoints : ∀ i, R i ≤ n)
    {i j : ι} (p : c (L i) = c (R i)) (q : c (L j) = c (R j)) :
    c (L i) = c (L j) := by
  rcases le_total i j with h | h
  · exact arc.2 _ _ _ _ (l h) (sep _ _) (r h) (endpoints _) ⟨p,q⟩
  exact (arc.2 _ _ _ _ (l h) (sep _ _) (r h) (endpoints _) ⟨q,p⟩).symm

lemma commonEnds {ι : Type} [Nonempty ι] (a b : ι → Bool)
    (same : ∀ i j, a i = b i → a j = b j → a i = a j) :
    ∃ i j, ∀ u v : Bool, ∀ d : ℕ,
      delta (a i) u + d + delta v (b j) = delta (a i) (b j) →
      ∀ k, delta (a k) u + d + delta v (b k) = delta (a k) (b k) := by
  have aux (i j : ι) (h : a i = b j) (hs : ∀ k, a k = b k → a k = a i) :
      ∀ u v : Bool, ∀ d : ℕ,
        delta (a i) u + d + delta v (b j) = delta (a i) (b j) →
        ∀ k, delta (a k) u + d + delta v (b k) = delta (a k) (b k) := by
    intro u v d t k
    specialize hs k
    rw [← h] at t
    have z : d = 0 := by simp [delta] at t; omega
    subst d
    have bits : ∀ x a b u v : Bool, (a = b → a = x) →
        delta x u + 0 + delta v x = delta x x →
        delta a u + 0 + delta v b = delta a b := by decide
    exact bits _ _ _ _ _ hs t
  by_cases m : ∃ i, a i = b i
  · obtain ⟨i,p⟩ := m
    exact ⟨i,i,aux i i p fun k q => same k i q p⟩
  by_cases p : ∃ i j, a i = b j
  · obtain ⟨i,j,h⟩ := p
    exact ⟨i,j,aux i j h fun k q => (m ⟨k,q⟩).elim⟩
  push Not at p
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨i,i,fun u v d t k => ?_⟩
  have sameA : a k = a i := by
    have p₁ := p i i
    have p₂ := p k i
    cases h : b i <;> simp [h] at p₁ p₂ <;> simp [p₁,p₂]
  have sameB : b k = b i := by
    have p₁ := p i i
    have p₂ := p i k
    cases h : a i <;> simp [h] at p₁ p₂ <;> simp [p₁,p₂]
  rwa [sameA,sameB]

lemma oneFan {ι : Type} [LinearOrder ι] {a b : ι → ℕ} (ma : Monotone a) (mb : Monotone b)
    {x : ι} {S : ι → Prop} (h : ∀ i, S i → a i = a x ∨ b i = b x)
    (lo : ∀ i, S i → x ≤ i) :
    (∀ i, S i → a i = a x) ∨ (∀ i, S i → b i = b x) := by
  by_cases p : ∀ i, S i → a i = a x
  · exact .inl p
  push Not at p
  obtain ⟨i,hi,ni⟩ := p
  have eq := (h i hi).resolve_left ni
  right
  intro j hj
  rcases le_total i j with ij|ji
  · exact (h j hj).resolve_left (by have := ma (lo i hi); have := ma ij; omega)
  exact ((mb ji).trans_eq eq).antisymm (mb (lo j hj))

namespace Proof

/-- `lem:copies` -/
theorem ordered_copies {ι : Type} [LinearOrder ι] [Nonempty ι] (n : ℕ) (c : ℕ → Bool)
    (arc : ArcBits n c) (L R : ι → ℕ) (l : Monotone L) (r : Monotone R)
    (sep : ∀ i j, L i ≤ R j) (ends : ∀ i, R i ≤ n) :
    ∃ i j, ∀ u v : Bool, ∀ d : ℕ,
      delta (c (L i)) u + d + delta v (c (R j)) = delta (c (L i)) (c (R j)) →
      ∀ k, delta (c (L k)) u + d + delta v (c (R k)) = delta (c (L k)) (c (R k)) := by
  exact commonEnds _ _ (fun _ _ => noOpposite n c arc L R l r sep ends)

/-- `lem:fans` -/
theorem ladder_shape {n : ℕ} (a b : Fin (n+1) → ℕ) (ma : Monotone a) (mb : Monotone b) :
    (∃ i, a 0 < a i ∧ a i < a (Fin.last n) ∧ b 0 < b i ∧ b i < b (Fin.last n)) ∨
    ∃ t : ℕ, t ≤ n+1 ∧
      ((∀ i : Fin (n+1), i.val < t → a i = a 0) ∨
       (∀ i : Fin (n+1), i.val < t → b i = b 0)) ∧
      ((∀ i : Fin (n+1), t ≤ i.val → a i = a (Fin.last n)) ∨
       (∀ i : Fin (n+1), t ≤ i.val → b i = b (Fin.last n))) := by
  by_cases p : ∃ i, a 0 < a i ∧ b 0 < b i
  · obtain ⟨x,dx,hx⟩ := Finset.exists_min_image
        (univ.filter fun i => a 0 < a i ∧ b 0 < b i) (fun i => i.val)
        (by obtain ⟨i,hi⟩ := p; exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
    have q := (mem_filter.mp dx).2
    by_cases m : a x < a (Fin.last n) ∧ b x < b (Fin.last n)
    · exact .inl ⟨x,q.1,m.1,q.2,m.2⟩
    right
    refine ⟨x.val, x.isLt.le,oneFan ma mb ?_ (fun i _ => Fin.zero_le i),?_⟩
    · intro i h
      have l := ma (Fin.zero_le i)
      have r := mb (Fin.zero_le i)
      by_contra! ne
      exact (not_le.mpr h) (hx i (mem_filter.mpr ⟨mem_univ i,by omega⟩))
    rcases not_and_or.mp m with h|h
    · exact .inl fun i hi => (ma (Fin.le_last i)).antisymm ((le_of_not_gt h).trans (ma hi))
    · exact .inr fun i hi => (mb (Fin.le_last i)).antisymm ((le_of_not_gt h).trans (mb hi))
  right
  refine ⟨n+1, le_rfl, oneFan ma mb ?_ (fun i _ => Fin.zero_le i),.inl (by intros; omega)⟩
  intro i _
  have l := ma (Fin.zero_le i)
  have r := mb (Fin.zero_le i)
  by_contra! ne
  exact p ⟨i,by omega⟩

/-- `thm:compact` -/
theorem compressed_size {ι : Type} [Fintype ι] (F : ℕ) (f q h : ι → ℕ)
    (budget : ∑ i, f i ≤ F) (pos : ∀ i, 0 < f i)
    (runs : ∀ i, q i ≤ 2 * max 1 (3 * f i - 3) + 1)
    (support : ∀ i, h i ≤ 6 * (q i) ^ 2) :
    ∑ i, h i ≤ 216 * F ^ 2 := by
  have part (i : ι) : q i ≤ 6 * f i := by
    have := pos i
    have := runs i
    omega
  have total : ∑ i, q i ≤ 6 * F := by
    calc
      _ ≤ ∑ i, 6 * f i := sum_le_sum fun i _ => part i
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left 6 budget
  calc
    _ ≤ ∑ i, 6 * ((6 * F) * q i) := by
      refine sum_le_sum fun i hi => (support i).trans ?_
      have m := (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hi).trans total
      rw [sq]
      exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ m)
    _ = 6 * (6 * F * ∑ i, q i) := by rw [← mul_sum, ← mul_sum]
    _ ≤ 6 * (6 * F * (6 * F)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ total)
    _ = 216 * F ^ 2 := by ring

end Proof

end
end CoopVerify
