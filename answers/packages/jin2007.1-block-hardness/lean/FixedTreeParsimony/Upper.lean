module

public import FixedTreeParsimony.Paint

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

variable {g : Augmentation} {f : Site} {k n : ℕ} {E : Edges}

theorem fixed_fees (g : Augmentation) (a : Finset Arc) :
    ∃ fee : Site → ℕ, ∀ c, (∃ σ, AtTips g c σ ∧ changes a σ ≤ fee c) ∧
      ∀ m, (∃ σ, AtTips g c σ ∧ changes a σ ≤ m) → fee c ≤ m := by
  let P := fun (c : Site) m => ∃ σ, AtTips g c σ ∧ changes a σ ≤ m
  have h (c : Site) : ∃ m, P c m := by
    let σ := fun v => c ((g.labels v).getD 0)
    exact ⟨changes a σ,σ,by intro v _ x h; simp [σ,h],le_rfl⟩
  exact ⟨fun c => Nat.find (h c),fun c => ⟨Nat.find_spec (h c),fun _ => Nat.find_min' (h c)⟩⟩

theorem cut_upper (n : ℕ) (E : Edges) (f : Site) :
    ∃ m, m + cutSize E f ≤ cap n E ∧
      FitsBlock (witness n f).takeTransfers (witness n f).vertices
        (witness n f).labels (data n E) m := by
  obtain ⟨fee,hf⟩ := fixed_fees (witness n f) (witness n f).takeTransfers
  refine ⟨((data n E).map fee).sum,?_,?_⟩
  · have h1 : (∑ i ∈ range n, fee (force i)) ≤ n := by
      simpa using sum_le_sum (f := fun i => fee (force i)) (g := fun _ => 1)
        (s := range n) (fun i hi => (hf _).2 _ (force_cost f i (mem_range.mp hi)))
    have h2 := tests_cap n E f fee (fun _ _ _ => (hf _).2 _ (test_cost f n _ _))
    rw [full_bill,cap,add_assoc,Nat.mul_comm (weight n E)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
  · have h (i : Fin (data n E).length) := (hf ((data n E).get i)).1
    choose σ hσ using h
    exact ⟨σ,fun i => (hσ i).1,
      (sum_le_sum fun i _ => (hσ i).2).trans_eq (sum_index fee _).symm⟩

theorem margin_bound (n : ℕ) (E : Edges) : E.length ≤ cap n E := by
  have hh : E.length ≤ margin n E := Nat.le_mul_of_pos_right _ (by omega)
  unfold cap
  omega

theorem recover (hE : inside n E) (hk : k ≤ E.length)
    {allow : Augmentation → Prop} (wide : ∀ g, allow g → g.relaxed (base n) n)
    {R : Fin (data n E).length → Fin (data n E).length → Prop}
    (h : ChoiceDecision allow (data n E) (cap n E - k) R) :
    ∃ f : Site, k ≤ cutSize E f := by
  obtain ⟨g,hg,fee,hf,h⟩ := partition_min wide h
  have h' := hk.trans (margin_bound n E)
  exact cut_lower hE hg hf (by omega)

theorem full_fit (hk : k ≤ cutSize E f) (n : ℕ) :
    AugmentationDecision (base n) n (data n E) (cap n E - k) := by
  obtain ⟨m,hm,σ,hσ,hs⟩ := cut_upper n E f
  exact ⟨_,legal f n,_,Augmentation.take (legal f n),σ,hσ,by omega⟩

theorem length_data (n : ℕ) (E : Edges) :
    (data n E).length = n * weight n E + 2 * E.length := by
  have h1 (l : List ℕ) : (l.flatMap (fun i => List.replicate (weight n E) (force i))).length =
      l.length * weight n E := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_replicate,ih,List.length_cons,
        Nat.add_mul,Nat.one_mul,add_comm]
  have h2 : (tests E).length = 2 * E.length := by
    clear h1
    unfold tests
    induction E with
    | nil => simp
    | cons e E ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [List.length_cons,List.length_nil]
      omega
  rw [data,List.length_append,h1,List.length_range,h2]

end Cut

end
end FixedTreeParsimony
