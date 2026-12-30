module

public import FixedTreeParsimony.Tests

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

variable {n k : ℕ} {E : Edges} {g : Augmentation} {fee : Site → ℕ} {f : Site}

theorem forced_bill (n m : ℕ) (fee : Site → ℕ) :
    (((List.range n).flatMap (fun i => List.replicate m (force i))).map fee).sum =
      m * ∑ i ∈ range n, fee (force i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih]
    simp [sum_range_succ,Nat.mul_add]

theorem full_bill (n : ℕ) (E : Edges) (fee : Site → ℕ) :
    ((data n E).map fee).sum =
      weight n E * (∑ i ∈ range n, fee (force i)) + ((tests E).map fee).sum := by
  rw [data,List.map_append,List.sum_append,forced_bill]

theorem tests_bill (n : ℕ) (hE : inside n E) (f : Site) (fee : Site → ℕ)
    (h : ∀ e ∈ E, ∀ p, 2*n + extra f e p ≤ fee (test e p)) :
    margin n E ≤ ((tests E).map fee).sum + cutSize E f := by
  induction E with
  | nil => simp [tests,cutSize,margin]
  | cons e E ih =>
    have h' := ih (fun _ h => hE _ (List.mem_cons_of_mem _ h))
      (fun _ he => h _ (List.mem_cons_of_mem _ he))
    have h1 := h e (List.mem_cons_self ..) false
    have h2 := h e (List.mem_cons_self ..) true
    have h3 := opposing f e
    unfold tests margin cutSize at h' ⊢
    unfold diff at h3
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
    omega

theorem tests_cap (n : ℕ) (E : Edges) (f : Site) (fee : Site → ℕ)
    (h : ∀ e ∈ E, ∀ p, fee (test e p) ≤ 2*n + extra f e p) :
    ((tests E).map fee).sum + cutSize E f ≤ margin n E := by
  induction E with
  | nil => simp [tests,cutSize,margin]
  | cons e E ih =>
    have h' := ih (fun _ he => h _ (List.mem_cons_of_mem _ he))
    have h1 := h e (List.mem_cons_self ..) false
    have h2 := h e (List.mem_cons_self ..) true
    have h3 := opposing f e
    unfold tests margin cutSize at h' ⊢
    unfold diff at h3
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
    omega

theorem force_ne (i : ℕ) (h : i < n) (hg : g.relaxed (base n) n)
    (hf : Feasible g (force i) (fee (force i))) : 1 ≤ fee (force i) := by
  have hx : tax i false 0 ∈ leafLabels (base n) := by
    rw [←List.mem_toFinset,(base_labels n).2,mem_range]
    simp [tax,pos]
    omega
  have h0 : 0 ∈ leafLabels (base n) := by
    rw [←List.mem_toFinset,(base_labels n).2,mem_range]
    omega
  exact min_positive hg hx h0 (by simp [force]) hf

theorem saturation (hmin : ∀ i < n, 1 ≤ fee (force i))
    (h : ((data n E).map fee).sum ≤ cap n E) :
    (∀ i < n, fee (force i) = 1) ∧ ∑ i ∈ range n, fee (force i) = n := by
  let w := fun i => fee (force i)
  have h1 : ∑ i ∈ range n, w i ≤ n := by
    by_contra! hh
    have h2 := Nat.mul_le_mul_left (weight n E) hh
    rw [Nat.mul_succ,Nat.mul_comm (weight n E) n] at h2
    rw [full_bill,cap,Nat.mul_comm (weight n E)] at h
    rw [Nat.mul_comm (weight n E) (∑ i ∈ range n, w i)] at h2
    have h3 : weight n E = margin n E + 1 := rfl
    unfold w at h2
    omega
  have h0 := tight (w := w) (c := 1) hmin (by simpa using h1)
  exact ⟨h0, (sum_congr rfl (fun i hi => h0 i (mem_range.mp hi))).trans (by simp)⟩

theorem cut_lower (hE : inside n E)
    (hg : g.relaxed (base n) n) (hf : ∀ c, Feasible g c (fee c))
    (hk : ((data n E).map fee).sum + k ≤ cap n E) :
    ∃ f : Site, k ≤ cutSize E f := by
  have hmin (i) (hi : i < n) := force_ne i hi hg (fee := fee) (hf _)
  obtain ⟨hs,ht⟩ := saturation hmin (E := E) (by omega)
  obtain ⟨D,hm,hp⟩ := screening hg
  obtain ⟨f,hd⟩ := decode hm (by
    intro i hi
    rw [←hs i hi]
    exact hp _ _ (hf _))
  have hc := tests_bill n hE f fee (by
    intro e he p
    obtain ⟨σ,hσ,hc⟩ := hp _ _ (hf (test e p))
    exact (test_floor (hE _ he).1 (hE _ he).2 hd hσ).trans hc)
  rw [full_bill,ht,cap,Nat.mul_comm (weight n E)] at hk
  exact ⟨f,by omega⟩

end Cut

end
end FixedTreeParsimony
