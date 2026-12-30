module

public import FitchEditing.ModelDefs

@[expose] public section

namespace FitchEditing

open Finset
open scoped Classical
variable {V : Type} {R T : Rel V} {w : Weight V}

theorem all_parallel {s : Shape} (c : Cotree s) (h : c.AllParallel) :
    c.Fitch ∧ c.NoSeries ∧ ∀ x y, c.arc x y = false := by
  induction c with
  | tip => exact ⟨trivial,trivial,fun _ _ => rfl⟩
  | fork m l r il ir =>
    cases m <;> simp only [Cotree.AllParallel] at h
    have a := il h.1
    have b := ir h.2
    refine ⟨h,⟨a.2.1,b.2.1⟩,?_⟩
    rintro (x|x) (y|y)
    · exact a.2.2 x y
    · rfl
    · rfl
    · exact b.2.2 x y

theorem prefix_strict (u v t : List ℕ) (h : u <+: t) :
    ¬ (t ++ 0 :: v) <+: u := by
  intro bad
  have a := h.length_le
  have b := bad.length_le
  simp only [List.length_append,List.length_cons] at b
  omega

theorem code_tree {s : Shape} (c : Cotree s) (h : c.Fitch) :
    ∃ (q : s.Leaf → List ℕ) (t : List ℕ), (∀ x y, c.arc x y = true ↔ ¬ q y <+: q x) ∧
       (c.NoSeries → ∀ x, q x <+: t) := by
  induction c with
  | tip => exact ⟨fun _ => [],[],by simp [Cotree.arc],fun _ _ => List.prefix_refl _⟩
  | @fork a b m l r il ir =>
    cases m with
    | parallel =>
      have f := all_parallel (.fork .parallel l r) h
      exact ⟨fun _ => [],[],by simp [f.2.2],fun _ _ => List.prefix_refl _⟩
    | series =>
      obtain ⟨u,_,ha,_⟩ := il h.1
      obtain ⟨v,_,hb,_⟩ := ir h.2
      refine ⟨Sum.elim (fun i => 0 :: u i) (fun i => 1 :: v i),[],?_,fun z => z.elim⟩
      rintro (x|x) (y|y) <;> simp [Cotree.arc,Mode.lr,Mode.rl,ha,hb,List.cons_prefix_cons]
    | forward =>
      obtain ⟨u,t,ha,hl⟩ := il h.1
      obtain ⟨v,d,hb,hr⟩ := ir h.2.1
      refine ⟨Sum.elim u (fun j => t ++ 0 :: v j),t ++ 0 :: d,?_,?_⟩
      · rintro (x|x) (y|y)
        · exact ha x y
        · exact iff_of_true rfl (prefix_strict _ _ _ (hl h.2.2 x))
        · exact iff_of_false (by simp [Cotree.arc,Mode.rl]) (not_not.mpr ((hl h.2.2 y).trans (List.prefix_append ..)))
        · simpa [Cotree.arc,List.prefix_append_right_inj,List.cons_prefix_cons] using hb x y
      · rintro z (x|x)
        · exact (hl h.2.2 x).trans (List.prefix_append ..)
        · exact (List.prefix_append_right_inj _).mpr (List.cons_prefix_cons.mpr ⟨rfl,hr z.2 x⟩)
    | backward =>
      obtain ⟨u,d,ha,hl⟩ := il h.1
      obtain ⟨v,t,hb,hr⟩ := ir h.2.1
      refine ⟨Sum.elim (fun i => t ++ 0 :: u i) v,t ++ 0 :: d,?_,?_⟩
      · rintro (x|x) (y|y)
        · simpa [Cotree.arc,List.prefix_append_right_inj,List.cons_prefix_cons] using ha x y
        · exact iff_of_false (by simp [Cotree.arc,Mode.lr]) (not_not.mpr ((hr h.2.2 y).trans (List.prefix_append ..)))
        · exact iff_of_true rfl (prefix_strict _ _ _ (hr h.2.2 x))
        · exact hb x y
      · rintro z (x|x)
        · exact (List.prefix_append_right_inj _).mpr (List.cons_prefix_cons.mpr ⟨rfl,hl z.1 x⟩)
        · exact (hr h.2.2 x).trans (List.prefix_append ..)

/-- `lem:trees` Every Fitch cotree admits prefix codes. -/
theorem cotree_coded (h : FitchRelation R) : Coded R := by
  obtain ⟨s,lab,c,hc,eq⟩ := h
  obtain ⟨q,_,d,_⟩ := code_tree c hc
  refine ⟨q ∘ lab.symm,fun x y => ?_⟩
  simpa only [Function.comp_apply,← eq,lab.apply_symm_apply] using d (lab.symm x) (lab.symm y)

end FitchEditing
