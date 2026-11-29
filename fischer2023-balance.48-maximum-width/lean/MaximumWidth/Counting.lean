module

public import MaximumWidth.General
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace MaximumWidth

private theorem term_le_sum (xs : Multiset ℕ) (a : ℕ) (mem : a ∈ xs) : a ≤ xs.sum := by
  induction xs using Multiset.induction_on with
  | empty => simp at mem
  | cons x xs ih =>
    rw [Multiset.sum_cons]
    rcases Multiset.mem_cons.mp mem with rfl | tail
    · exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

theorem child_bags_spec (h n : ℕ) (candidates : Finset (Rooted h))
    (c : {ms : Multiset (Rooted h) // 2≤ms.card}) :
    c ∈ childBags h n candidates ↔
      (∀ t∈c.val, t∈candidates) ∧ (c.val.map (leafCount h)).sum≤n := by
  constructor
  · intro hin
    obtain ⟨k,kr,hm⟩ := Finset.mem_biUnion.mp hin
    by_cases many : 2≤k
    · rw [dite_eq_left many] at hm
      obtain ⟨s,hs,hc⟩ := Finset.mem_image.mp hm
      subst c
      obtain ⟨mem,bound⟩ := Finset.mem_filter.mp hs
      exact ⟨Finset.mem_sym_iff.mp mem,bound⟩
    · simp [many] at hm
  · rintro ⟨support,budget⟩
    have base := (multiset_additivity c.val (fun _ => 1) (leafCount h)
      (fun t _ => general_leaves_pos h t)).1
    rw [sum_constants,Nat.mul_one] at base
    have order : c.val.card ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    apply Finset.mem_biUnion.mpr
    refine ⟨c.val.card,order,?_⟩
    rw [dite_eq_left c.property]
    let s : Sym (Rooted h) c.val.card := ⟨c.val,rfl⟩
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr
      ⟨Finset.mem_sym_iff.mpr support,budget⟩,Subtype.ext rfl⟩

/-- The construction lists exactly the equidepth shapes at the designated depth. -/
theorem layer_spec (h n : ℕ) (t : Rooted h) :
    t ∈ layer h n ↔ EqualDepth h t h ∧ leafCount h t≤n := by
  induction h with
  | zero =>
    cases t
    change (() : Unit) ∈ (if 1≤n then {()} else ∅) ↔ 0=0 ∧ 1≤n
    by_cases pos : 1≤n
    · rw [ite_eq_left pos]
      exact ⟨fun _ => ⟨rfl,pos⟩,fun _ => Finset.mem_singleton_self _⟩
    · rw [ite_eq_right pos]
      exact ⟨fun hm => False.elim (Finset.notMem_empty _ hm),fun hi => False.elim (pos hi.2)⟩
  | succ h ih =>
    cases t with
    | inl u =>
      constructor
      · intro hm
        rw [layer] at hm
        obtain ⟨c,_,he⟩ := Finset.mem_map.mp hm
        change Sum.inr c = Sum.inl u at he
        cases he
      · rintro ⟨dep,_⟩
        change h+1=0 at dep
        omega
    | inr c =>
      rw [layer]
      have contains : (Sum.inr c : Rooted (h+1)) ∈ (childBags h n (layer h n)).map
          ⟨Sum.inr, Sum.inr_injective⟩ ↔ c ∈ childBags h n (layer h n) := by
        simp
      refine Iff.trans contains ?_
      rw [child_bags_spec]
      change _ ↔ (∀ x ∈ c.val, EqualDepth h x h) ∧ (c.val.map (leafCount h)).sum≤n
      constructor
      · rintro ⟨support,budget⟩
        exact ⟨fun x hx => (ih x).mp (support x hx) |>.1,budget⟩
      · rintro ⟨all,budget⟩
        refine ⟨fun x hx => (ih x).mpr ⟨all x hx,?_⟩,budget⟩
        have le : leafCount h x ≤ (c.val.map (leafCount h)).sum :=
          term_le_sum _ _ (Multiset.mem_map_of_mem (leafCount h) hx)
        exact le.trans budget

theorem exact_layer_spec (h n : ℕ) (t : Rooted h) :
    t ∈ layerExact h n ↔ EqualDepth h t h ∧ leafCount h t=n := by
  rw [layerExact,Finset.mem_filter,layer_spec]
  constructor
  · exact fun ⟨⟨eq,_⟩,size⟩ => ⟨eq,size⟩
  · exact fun ⟨eq,size⟩ => ⟨⟨eq,size.le⟩,size⟩

/-- The exact catalogue of all maximum-width arbitrary tree shapes. Each
    equidepth shape is represented at its actual leaf depth. -/
theorem maximizing_shapes_spec (n h : ℕ) (t : Rooted h) :
    (⟨h,t⟩ : Σ h : ℕ, Rooted h) ∈ maximizingShapes n ↔
      EqualDepth h t h ∧ leafCount h t=n := by
  rw [maximizingShapes,Finset.mem_sigma,exact_layer_spec]
  constructor
  · exact And.right
  · rintro ⟨dep,size⟩
    have pow := (equal_depth_order h t h dep).2
    rw [size] at pow
    have le := Nat.le_log_of_pow_le (by decide : 1<2) pow
    exact ⟨Finset.mem_range.mpr (show h<Nat.log 2 n+1 by omega),dep,size⟩

theorem maximizing_shapes_count (n : ℕ) :
    (maximizingShapes n).card =
      ∑ h ∈ Finset.range (Nat.log 2 n+1), (layerExact h n).card := by
  rw [maximizingShapes,Finset.card_sigma]

end MaximumWidth
