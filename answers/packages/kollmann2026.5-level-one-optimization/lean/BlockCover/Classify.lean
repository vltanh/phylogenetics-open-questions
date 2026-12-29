module

public import BlockCover.Faces

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {B X Y Z : Network} {x y z m n l : ℕ} {p q r : Prop}

lemma classify (d : Triple B x X y Y z Z) (f : Faces B x y z)
    (a : Exact X m p) (b : Exact Y n q) (h : Exact Z l r)
    (s : p) (u : q) (v : r) :
    Dual (tasks (triple B x X y Y z Z) true) (m*n) l := by
  let G := triple B x X y Y z Z
  let σ : Fin m × Fin n ≃ Fin (m*n) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨A,α,i,ia⟩ := witness a s
  obtain ⟨E,β,j,ib⟩ := witness b u
  obtain ⟨H,γ,k,ih⟩ := witness h v
  obtain ⟨T,t,no⟩ := f.test
  choose O I J K o lx ly lz dec using fun w : Row G => d.decode w.property
  let flag (w : Row G) : Dir :=
    if wins B (O w) = z then some (decide (Reduced B (T true) (O w) true)) else none
  let tag (w : Row G) := (σ (α ⟨I w,lx w⟩, β ⟨J w,ly w⟩),γ ⟨K w,lz w⟩)
  refine ⟨tag,flag,?_,?_⟩
  · rintro ⟨slot,k₀⟩ bit
    obtain ⟨⟨i₀,j₀⟩,rfl⟩ := σ.surjective slot
    have m := (t bit).1
    refine ⟨_,⟨_,d.include_display m (i i₀) (j j₀) (k k₀),rfl⟩,?_⟩
    intro w r
    obtain ⟨z₀,z₁,z₂,z₃⟩ := dec w _ _ _ _ m (i i₀) (j j₀) (k k₀) true (Or.inl rfl) r
    obtain ⟨mx,my,mz⟩ := (t bit).2
    constructor
    · exact Prod.ext (congrArg σ (Prod.ext (ia _ _ (z₁ mx)) (ib _ _ (z₂ my)))) (ih _ _ (z₃ mz))
    by_cases g : wins B (O w) = z
    · cases bit
      · simp [allows,flag,g,no _ (o w) g z₀]
      simp [allows,flag,g,z₀]
    exact Or.inl (by simp [flag,g])
  intro k₀
  have m := d.top.tip_display d.z_in
  let i₀ := (⟨0,a.pos⟩ : Fin _)
  refine ⟨_,⟨_,d.include_display m (i i₀) (j ⟨0,b.pos⟩) (k k₀),rfl⟩,?_⟩
  intro w r
  obtain ⟨z₀,_,_,z₃⟩ := dec w _ _ _ _ m (i i₀) (j ⟨0,b.pos⟩) (k k₀) true (Or.inl rfl) r
  have e := (reduced_tip _).mp z₀ rfl
  exact ⟨ih _ _ (z₃ (by simp)),by simp [flag,e]⟩

end Layers
end
end BlockCover
