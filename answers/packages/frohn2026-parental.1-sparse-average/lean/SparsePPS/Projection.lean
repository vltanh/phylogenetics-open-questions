module

public import SparsePPS.Mass

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

variable {N : Network} {x y v u h t : ℕ}

variable {b : Bool} {a : ℕ → Bool → ℚ} {p : ℕ → ℚ}

def due (N : Network) (a : ℕ → Bool → ℚ) (s : Bool) (h : ℕ) :=
  if observedBelow N h s then positive (1 - ∑ u ∈ parents N h, a u s) else 0

def traceSet (N : Network) (h v : ℕ) := (down N h).filter fun u => reaches N u v

namespace Valid

variable (hg : Valid N)
include hg

lemma telescoping (hh : h ∈ hybrids N) (hp : reaches N h v)
    (a : ℕ → Bool → ℚ) (s : Bool) :
    a v s - (∑ u ∈ parents N h, a u s) ≤ ∑ x ∈ traceSet N h v, fee N a s x := by
  induction hp with
  | refl =>
    have hm := down_iff.mpr ⟨(hybrid_iff.mp hh).1, reaches.refl h⟩
    exact (le_max_right _ _).trans
      (single_le_sum (f := fee N a s) (fun i _ => fee_nonneg N a s i)
        (mem_filter.mpr ⟨hm, reaches.refl h⟩))
  | @tail u v hp he ih =>
    have hv : v ∈ traceSet N h v := mem_filter.mpr
      ⟨down_iff.mpr ⟨(hg.ends he).2, hp.tail he⟩, reaches.refl _⟩
    have hs : traceSet N h u ⊆ (traceSet N h v).erase v := by
      intro x hx
      obtain ⟨hx, hxu⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨fun h => hg.no_back he (h ▸ hxu), mem_filter.mpr ⟨hx, hxu.tail he⟩⟩
    have hle := ih.trans (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => fee_nonneg N a s i)
    have hf : a v s - a u s ≤ fee N a s v := by
      rw [fee, hg.after hh hp he, sum_singleton]
      exact le_max_right _ _
    rw [← add_sum_erase _ _ hv]
    linarith

lemma due_le (hh : h ∈ hybrids N) (ha : NativeFeasible N b a) (s : Bool) :
    due N a s h ≤ ∑ v ∈ down N h, fee N a s v := by
  have hz := sum_nonneg (s := down N h) (fun x _ => fee_nonneg N a s x)
  unfold due
  split
  · rename_i hobs
    obtain ⟨v, hv, hp, hv'⟩ := hobs
    refine max_le hz ?_
    have hle := hg.telescoping hh hp a s
    rw [ha.2.1 _ hv, hv', ite_eq_left rfl] at hle
    exact hle.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun i _ _ => fee_nonneg N a s i)
  exact hz

lemma penalty_eq (hh : h ∈ hybrids N) (ha : NativeFeasible N b a) :
    penalty N (project a) h = due N a true h + due N a false h := by
  have hf : (∑ u ∈ parents N h, a u false) = 2 - ∑ u ∈ parents N h, a u true := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ parents N h, (1 : ℚ) :=
        sum_congr rfl fun _ hu => hg.mass_one ha (hg.above_hybrid hh (parents_iff.mp hu).2)
      _ = _ := by simp [(hybrid_iff.mp hh).2]
  unfold penalty due project
  rw [hf, show 1 - ((2 : ℚ) - ∑ u ∈ parents N h, a u true) =
    (∑ u ∈ parents N h, a u true) - 1 by ring]

lemma lower_bound (ha : NativeFeasible N b a) :
    ReducedCost N (project a) ≤ NativeCost N a := by
  rw [reduced_eq, hg.partition a, hg.upper_fee ha]
  refine add_le_add le_rfl (sum_le_sum fun h hh => ?_)
  rw [hg.penalty_eq hh ha, add_comm]
  unfold charge
  rw [sum_add_distrib]
  exact add_le_add (hg.due_le hh ha _) (hg.due_le hh ha _)

end Valid

end SparsePPS
