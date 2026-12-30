module

public import ReachableNJ.Cherry

public section

namespace ReachableNJ

open Finset

variable {α ι : Type*} [DecidableEq α]

/-- A nonempty active set may include unused labels. An empty profile
imposes no constraint even though there is no tree on the empty leaf set. -/
theorem active_compatibility_iff [Fintype ι] (Q : ι → Quartet α) (S : Finset α)
    (ne : S.Nonempty) (hm : ∀ i j, Q i j ∈ S) :
    Feasible Q S ↔ IsEmpty ι ∨ Compatible Q := by
  have sub : profileTaxa Q ⊆ S := by
    intro x hx
    obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp hx
    exact hm i j
  constructor
  · rintro ⟨t, ht, he, hd⟩
    rcases isEmpty_or_nonempty ι with h | h
    · exact Or.inl h
    obtain ⟨i⟩ := h
    have mem (j k) : Q j k ∈ profileTaxa Q :=
      mem_image.mpr ⟨(j,k), mem_univ _, rfl⟩
    obtain ⟨u,hu,hleaves,display⟩ := pullback_full (profileTaxa Q) id t ht ⟨_,mem i 0⟩
      (fun _ hx => he.symm ▸ sub hx)
    exact Or.inr ⟨u,hu,hleaves,fun j => display _ (mem j)
      (hd j (Or.inl ⟨hm j 0, hm j 1, Or.inl (hm j 2)⟩))⟩
  · rintro (h | ⟨t,ht,he,hd⟩)
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨u,hu,he,_⟩ := Tree.extend_to (.leaf x) trivial S (singleton_subset_iff.mpr hx)
      exact ⟨u,hu,he,fun i => (h.false i).elim⟩
    · obtain ⟨u,hu,hleaves,display⟩ := Tree.extend_to t ht S (he.symm ▸ sub)
      exact ⟨u,hu,hleaves,fun i _ => display _ (hd i)⟩

theorem maximal_run_exists (Q : ι → Quartet α) (S : Finset α) (ne : S.Nonempty) :
    ∃ joins z, ExactRun Q S joins z := by
  induction S using Finset.strongInductionOn generalizing ι with
  | _ S ih =>
    by_cases stop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Allowed Q S x y
    · obtain ⟨z,hz⟩ := ne
      exact ⟨[], z, .stop hz stop⟩
    push Not at stop
    obtain ⟨x,hx,y,hy,hne,ha⟩ := stop
    obtain ⟨rest,z,run⟩ := ih _ (erase_ssubset hy) (surviving Q x y)
      ⟨x,mem_erase.mpr ⟨hne,hx⟩⟩
    exact ⟨(x,y)::rest, z, .join hx hy hne ha run⟩

/-- Every maximal admissible history on a feasible profile contracts to
one active label. Its recorded joins reconstruct a displaying binary tree. -/
theorem exact_run_iff (Q : ι → Quartet α) (S : Finset α)
    (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (joins : List (α × α)) (z : α) (run : ExactRun Q S joins z) :
    Feasible Q S ↔ joins.length + 1 = S.card ∧ (rebuild z joins).WellFormed ∧
      (rebuild z joins).leaves = S ∧ ∀ i, (rebuild z joins).Displays (Q i) := by
  constructor
  · intro feasible
    induction run with
    | @stop I Q S z hz blocked =>
      have small : ¬2 ≤ S.card := by
        intro hn
        obtain ⟨x,hx,y,hy,hne,ha⟩ := exact_progress Q S hg hm hn feasible
        exact blocked x hx y hy hne ha
      have eq : {z} = S := eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
        (by rw [card_singleton]; omega)
      refine ⟨by rw [← eq]; simp, trivial, eq, ?_⟩
      intro i
      have same (j) : Q i j = z := mem_singleton.mp (eq.symm ▸ hm i j)
      exact False.elim ((by decide : (0 : Fin 4) ≠ 1) (hg i ((same 0).trans (same 1).symm)))
    | @join I Q S x y z rest hx hy hne permit _ ih =>
      obtain ⟨apart,next⟩ := (allowed_iff_surviving Q S x y hx hne hm).mp permit
      obtain ⟨count,ht,he,hd⟩ := ih (fun i => i.2)
        (fun i => identified_mem Q S x y hx hne hm i.1) next
      obtain ⟨wf,leaves,_,all⟩ := graft_witness Q S x y hx hy hne hm apart
        (rebuild z rest) ht he hd
      refine ⟨?_,wf,leaves,all⟩
      rw [card_erase_of_mem hy] at count
      rw [List.length_cons]
      omega
  · rintro ⟨_,wf,leaves,all⟩
    exact ⟨rebuild z joins,wf,leaves,fun i _ => all i⟩

end ReachableNJ
