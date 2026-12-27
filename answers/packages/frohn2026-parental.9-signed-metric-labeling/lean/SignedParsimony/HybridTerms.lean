module

public import SignedParsimony.TreeTerms
public import SignedParsimony.Binary

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {v h : ℕ}

lemma parent_data (s : SemiSimplex N) (hh : h ∈ N.reticulations) :
    first N h ∈ free N ∧ last N h ∈ free N ∧ first N h ≠ last N h := by
  obtain ⟨pe,ne⟩ := parent_pair hh
  exact ⟨retic_parent s hh (pe.symm ▸ mem_insert_self ..),
    retic_parent s hh (pe.symm ▸ mem_insert_of_mem (mem_singleton_self _)),ne⟩

def whenSet (t : Bool) (w : ℤ) := if t then w else 0

lemma unary_spread (s : SemiSimplex N) (x : Assignment) (w : ℕ → ℤ) :
    (∑ v ∈ free N, whenSet (x v)
      (∑ h ∈ N.reticulations.filter (fun h => v ∈ N.parents h), w h)) =
    ∑ h ∈ N.reticulations, (whenSet (x (first N h)) (w h) +
      whenSet (x (last N h)) (w h)) := by
  have spread (v) : whenSet (x v)
      (∑ h ∈ N.reticulations.filter (fun h => v ∈ N.parents h), w h) =
      ∑ h ∈ N.reticulations, if v ∈ N.parents h then whenSet (x v) (w h) else 0 := by
    cases hv : x v <;> simp [whenSet,sum_filter]
  simp_rw [spread]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro h hh
  have sub : N.parents h ⊆ free N := fun _ hv => retic_parent s hh hv
  have ne : first N h ∉ ({last N h} : Finset ℕ) :=
    fun h' => (parent_pair hh).2 (mem_singleton.mp h')
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    (parent_pair hh).1,sum_insert ne,sum_singleton]

lemma pair_hit (s : SemiSimplex N) (hh : h ∈ N.reticulations) :
    ((pairs (free N)).filter (fun e => N.parents h = {e.1,e.2})) =
      {ordered (first N h) (last N h)} := by
  obtain ⟨hu,hv,ne⟩ := parent_data s hh
  ext e
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨he,eq⟩
    have lt := (pair_mem.mp he).2
    exact (ordered_of_set ne lt (eq.symm.trans (parent_pair hh).1)).symm
  intro eq
  rw [eq,ordered_set]
  exact ⟨ordered_mem hu hv ne,(parent_pair hh).1⟩

lemma pair_spread (s : SemiSimplex N) (x : Assignment) (w : ℕ → ℤ) :
    (∑ e ∈ pairs (free N), (∑ h ∈ N.reticulations.filter (fun h => N.parents h = {e.1,e.2}),
      w h) * delta x e) =
    ∑ h ∈ N.reticulations, w h * delta x (first N h,last N h) := by
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro h hh
  rw [← sum_filter,pair_hit s hh,sum_singleton,ordered_delta]

lemma single_binary (s : SemiSimplex N) (hh : h ∈ N.reticulations)
    (label : Character) (x : Assignment) :
    2 * (binaryTable N label h (completeBits N label x (first N h))
       (completeBits N label x (last N h)) : ℤ) =
      2 * (hasColor N label h 1 : ℤ) +
        (whenSet (x (first N h)) ((hasColor N label h 0 : ℤ) - hasColor N label h 1) +
         whenSet (x (last N h)) ((hasColor N label h 0 : ℤ) - hasColor N label h 1)) -
      ((hasColor N label h 1 : ℤ) + hasColor N label h 0) *
        delta x (first N h,last N h) := by
  obtain ⟨hu,hv,_⟩ := parent_data s hh
  rw [free_completion hu,free_completion hv]
  generalize first N h = i
  generalize last N h = j
  cases l : x i <;> cases r : x j <;> simp [l,r,delta,binaryTable,whenSet,bitVal] <;> ring

lemma hybrid_terms (s : SemiSimplex N) (label : Character) (x : Assignment) :
    2 * (tableCost N (binaryTable N label) (completeBits N label x) : ℤ) =
      (∑ h ∈ N.reticulations, 2 * (hasColor N label h 1 : ℤ)) +
      (∑ v ∈ free N, whenSet (x v)
        (∑ h ∈ N.reticulations.filter (fun h => v ∈ N.parents h),
          ((hasColor N label h 0 : ℤ) - hasColor N label h 1))) -
      ∑ e ∈ pairs (free N), (∑ h ∈ N.reticulations.filter (fun h => N.parents h = {e.1,e.2}),
          ((hasColor N label h 1 : ℤ) + hasColor N label h 0)) * delta x e := by
  rw [tableCost,Nat.cast_sum,mul_sum,unary_spread s,pair_spread s,← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun h hh => single_binary s hh label x

end SignedParsimony
