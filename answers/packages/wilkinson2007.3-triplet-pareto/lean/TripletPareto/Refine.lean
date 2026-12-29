module

public import TripletPareto.Refinement

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {X : Type} {H : Family X} {a : Taxon → X}

theorem refine_list (l : Laminar H) (xs : List Taxon) (nd : xs.Nodup) :
    ∃ t, Refines H a xs t := by
  by_cases tr : ∃ C, ProperTrace H a xs C
  · obtain ⟨C,p,m⟩ := bounded_argmax (fun C => SideSize xs (C ∘ a)) xs.length
      (fun _ => List.length_filter_le _ _) tr
    obtain ⟨u,hu,yes⟩ := p.2.1
    obtain ⟨v,hv,no⟩ := p.2.2
    let L := side xs (C ∘ a)
    let R := side xs (fun x => ¬ C (a x))
    have sl : L.length < xs.length := side_shorter hv no
    have sr : R.length < xs.length := side_shorter (f:=fun x => ¬ C (a x)) hu (fun h => h yes)
    obtain ⟨s,⟨vs,hs⟩,ds⟩ := refine_list l L (List.filter_sublist.nodup nd)
    obtain ⟨t,⟨vt,ht⟩,dt⟩ := refine_list l R (List.filter_sublist.nodup nd)
    have left (x) : has (leaves s) x = true ↔ x ∈ xs ∧ C (a x) := (hs x).trans side_mem
    have right (x) : has (leaves t) x = true ↔ x ∈ xs ∧ ¬ C (a x) := (ht x).trans side_mem
    refine ⟨.fork s t,⟨⟨vs,vt,?_⟩,?_⟩,?_⟩
    · exact bits_disjoint _ _ (fun x h k => ((right x).mp k).2 ((left x).mp h).2)
    · intro x
      simp only [leaves,bits_union,left,right]
      by_cases e : C (a x) <;> simp [e]
    intro x hx y hy z hz d
    change 0 < hits s (x,y,z) + hits t (x,y,z) +
      (if Cross (x,y,z) (leaves s) (leaves t) then 1 else 0)
    by_cases cx : C (a x)
    · have cy := trace_pair l p m hx hy hz d cx
      by_cases cz : C (a z)
      · have w : 0 < hits s (x,y,z) := ds x (side_mem.mpr ⟨hx,cx⟩) y
          (side_mem.mpr ⟨hy,cy⟩) z (side_mem.mpr ⟨hz,cz⟩) d
        omega
      have e : Cross (x,y,z) (leaves s) (leaves t) :=
        .inl ⟨(left _).mpr ⟨hx,cx⟩,(left _).mpr ⟨hy,cy⟩,(right _).mpr ⟨hz,cz⟩⟩
      rw [ite_eq_left e]
      omega
    have cy : ¬C (a y) := fun y' => cx (trace_pair l p m hy hx hz (flip_show d) y')
    by_cases cz : C (a z)
    · have e : Cross (x,y,z) (leaves s) (leaves t) :=
        .inr ⟨(right _).mpr ⟨hx,cx⟩,(right _).mpr ⟨hy,cy⟩,(left _).mpr ⟨hz,cz⟩⟩
      rw [ite_eq_left e]
      omega
    have w : 0 < hits t (x,y,z) := dt x (side_mem.mpr ⟨hx,cx⟩) y
      (side_mem.mpr ⟨hy,cy⟩) z (side_mem.mpr ⟨hz,cz⟩) d
    omega
  obtain ⟨t,h⟩ := flat_exists xs nd
  refine ⟨t,h,?_⟩
  rintro x hx y _ z hz ⟨C,hc,cx,_,cz⟩
  exact (tr ⟨C,hc,⟨x,hx,cx⟩,z,hz,cz⟩).elim
termination_by xs.length

/-- `lem:refine` Every laminar family projected onto six labels has a binary refinement preserving its displayed triples. -/
theorem six_refinement (l : Laminar H) (a : Taxon → X) :
    ∃ t, Valid t ∧ leaves t = 63 ∧ ∀ q, Restricts H a q → Displays t q := by
  obtain ⟨t,⟨v,e⟩,h⟩ := refine_list (a:=a) l _ (List.nodup_finRange 6)
  exact ⟨t,v,bits_full _ (fun x => (e x).mpr (List.mem_finRange _)),
    fun q => h _ (List.mem_finRange _) _ (List.mem_finRange _) _ (List.mem_finRange _)⟩

end
end TripletPareto
