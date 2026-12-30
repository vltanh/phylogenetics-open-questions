module

public import TripletPareto.Distinct

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat} {H : Family (Label r)}

theorem valid_iff : ∀ x y z : Taxon,
    (x,y,z) ∈ validTriples ↔ x < y ∧ x ≠ z ∧ y ≠ z := by
  decide +kernel

theorem assigned_canonical (i : Fin r) (q : Triple) (u : q ∈ validTriples) :
    Canonical (assign i q) := by
  obtain ⟨x,y,z⟩ := q
  obtain ⟨xy,xz,yz⟩ := (valid_iff x y z).mp u
  have inj (a b : Taxon) (d : a ≠ b) : sectionAt i a ≠ sectionAt i b := fun e =>
    d ((forget_section i _).symm.trans ((congrArg forget e).trans (forget_section i _)))
  refine ⟨?_,inj _ _ xz,inj _ _ yz⟩
  change number (sectionAt i x) < number (sectionAt i y)
  have a : x.val < y.val := xy
  have b : y.val < 6 := y.isLt
  have c : x.val < 5 := by omega
  by_cases d : y.val < 5
  · simpa [number,sectionAt,d,c]
  simp [number,sectionAt,d,c]
  omega

theorem extra_canonical (q : Request r) (e : q ∈ extra r) : Canonical q := by
  simp only [extra,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_map] at e
  obtain ⟨i,_,j,⟨_,ij⟩,⟨x,_,rfl⟩|⟨k,⟨_,jk⟩,rfl⟩⟩ := e <;>
    simp [Canonical,number] <;> omega

theorem listed_sound (i : Fin r) (q : Request r) (m : q ∈ listed i) : Canonical q := by
  rcases List.mem_append.mp m with n|n
  · rcases List.mem_append.mp n with b|b
    · obtain ⟨u,_,e⟩ := (block_iff _ _ _).mp b
      exact e ▸ assigned_canonical i _ u
    obtain ⟨j,_,d⟩ := List.mem_flatMap.mp b
    obtain ⟨u,_,e⟩ := (block_iff _ _ _).mp d
    exact e ▸ assigned_canonical j _ u
  exact extra_canonical _ n

theorem listed_copy (i j : Fin r) (q : Triple) (d : q ∈ validTriples) :
    assign j q ∈ listed i := by
  apply List.mem_append_left
  cases e : anchored q with
  | true =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,
      List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨d,e⟩,rfl⟩⟩)
  | false =>
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨d,by simp [e]⟩,?_⟩
    simp [anchored] at e
    rw [assign,assign,nonpivot_eq i j _ e.1.1,nonpivot_eq i j _ e.1.2,nonpivot_eq i j _ e.2]

theorem original_inj (x y : Fin 5) (e : x ≠ y) : original x ≠ original y :=
  fun h => e (Fin.ext (congrArg (fun v : Taxon => v.val) h))

theorem listed_complete (i : Fin r) (q : Request r) (c : Canonical q)
    (m : H ∈ growProfile r) (s : recorded H q) : q ∈ listed i := by
  obtain ⟨t,a,rfl⟩ := List.mem_map.mp m
  have ht := example_mem _ a
  have l := (grown_binary ht r).1
  rcases q with ⟨x|j,y|k,z|u⟩ <;> simp [Canonical,number] at c
  · have d : (original x,original y,original z) ∈ validTriples :=
      (valid_iff _ _ _).mpr ⟨c.1,original_inj _ _ c.2.1,original_inj _ _ c.2.2⟩
    simpa only [assign,section_old] using listed_copy i i _ d
  · have d : (original x,original y,5) ∈ validTriples :=
      (valid_iff _ _ _).mpr ⟨c,original_ne _,original_ne _⟩
    have h := listed_copy i u _ d
    rw [assign,section_old,section_old] at h
    exact h
  · have d : (original x,5,original z) ∈ validTriples :=
      (valid_iff _ _ _).mpr ⟨x.isLt,original_inj _ _ c.2,Ne.symm (original_ne _)⟩
    have h := listed_copy i k _ d
    rw [assign,section_old,section_old] at h
    exact h
  · exact (incompatible l (copies_show ht k u x) (flip_show s)).elim
  · omega
  · omega
  · exact List.mem_append_right _ (pair_mem j k c z)
  by_cases e : k < u
  · exact List.mem_append_right _ (prefix_mem j k u c.1 e)
  have f : u < k := by omega
  exact (incompatible l (prefix_show t (by omega : j < k) f) s).elim

end
end TripletPareto
