module

public import QuartetBlob.Length

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {cap i a b k : ℕ} {P : Drawing}

def Fan (b : ℕ) (P : Drawing) :=
  (∀ d ∈ P, d.1 = 1 ∨ Border d.1 d.2) ∧ ∀ i, 0 < i → 2*i ≤ b → (1,2*i) ∈ P

lemma fan_grow (r : Region cap 1 a P k) (f : Fan a P) (h : Border a b) :
    ∃ Q, Region cap 1 b Q (k+1) ∧ Fan b Q ∧
      ∀ i, i ∈ hybrids Q ↔ i ∈ hybrids P ∨ b = 2*i+1 := by
  have s : Region cap a b {(a,b)} 1 := Region.border h
  have j := Region.join r s (Or.inl rfl)
  refine ⟨_,j,⟨?_,?_⟩,?_⟩
  · intro d hd
    simp only [mem_insert,mem_union,mem_singleton] at hd
    rcases hd with rfl|u|rfl
    · exact Or.inl rfl
    · exact f.1 _ u
    exact Or.inr h
  · intro t ht v
    by_cases w : 2*t ≤ a
    · exact mem_insert_of_mem (mem_union_left _ (f.2 _ ht w))
    unfold Border at h
    rw [show 2*t=b by omega]
    exact mem_insert_self _ _
  intro i
  rw [hybrid_union s,mem_union,hybrid_side]

lemma prefix_fan (cap : ℕ) (H : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ k P, Region cap 1 (2*m) P k ∧ Fan (2*m) P ∧
      ∀ i, i ∈ hybrids P ↔ i ∈ H ∧ 0 < i ∧ i < m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      refine ⟨1,{(1,2)},Region.border (Or.inl rfl),⟨?_,?_⟩,?_⟩
      · simp
      · intro i u v
        rw [show i=1 by omega]
        exact mem_singleton_self _
      intro i
      rw [hybrid_side]
      omega
    obtain ⟨k,P,r,f,t⟩ := ih (by omega)
    by_cases y : m ∈ H
    · obtain ⟨Q,u,v,g⟩ := fan_grow r f (show Border (2*m) (2*m+1) from Or.inl rfl)
      obtain ⟨S,j,l,o⟩ := fan_grow u v (show Border (2*m+1) (2*(m+1)) from Or.inl (by omega))
      refine ⟨_,_,j,l,?_⟩
      intro i
      rw [o,g,t]
      by_cases e : i=m
      · subst i
        simp [y,show 0 < m by omega]
      by_cases hi : i ∈ H <;> simp [hi] <;> omega
    obtain ⟨Q,u,v,g⟩ := fan_grow r f (show Border (2*m) (2*(m+1)) from Or.inr ⟨by omega,by omega⟩)
    refine ⟨_,_,u,v,?_⟩
    intro i
    rw [g,t]
    by_cases e : i=m
    · subst i
      simp [y] ; omega
    by_cases hi : i ∈ H <;> simp [hi] <;> omega

lemma fan_exists (hn : 4 ≤ n) (H : Finset ℕ) (inside : ∀ i ∈ H, i < n) :
    ∃ cap k P, FullRange n cap ∧ Region cap 1 cap P k ∧ Fan cap P ∧
      ∀ i, i ∈ hybrids P ↔ i ∈ H ∧ 0 < i := by
  by_cases h : n-1 ∈ H
  · let cap := 2*n-1
    obtain ⟨k,P,r,f,t⟩ := prefix_fan cap H (n-1) (by omega)
    obtain ⟨Q,u,v,g⟩ := fan_grow r f (show Border (2*(n-1)) cap from Or.inl (by unfold cap; omega))
    refine ⟨cap,_,_,Or.inr (by unfold cap; omega),u,v,?_⟩
    intro i
    rw [g,t]
    unfold cap
    by_cases eq : i = n-1
    · subst i
      simp [h] ; omega
    by_cases hi : i ∈ H
    · have := inside _ hi
      simp [hi] ; omega
    simp [hi] ; omega
  let cap := 2*(n-1)
  obtain ⟨k,P,r,f,t⟩ := prefix_fan cap H (n-1) (by omega)
  refine ⟨cap,k,P,Or.inl (by unfold cap; omega),r,f,?_⟩
  intro i
  rw [t]
  by_cases eq : i = n-1
  · subst i
    simp [h]
  by_cases hi : i ∈ H
  · have := inside _ hi
    simp [hi] ; omega
  simp [hi]

end QuartetBlobProof
