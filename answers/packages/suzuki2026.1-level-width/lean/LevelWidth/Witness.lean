module

public import LevelWidth.PackingDefs

set_option autoImplicit false

@[expose] public section

namespace LevelWidthProof

open LevelWidth

/-- A pairwise block witness has a common no-cut extension. -/
theorem common_block {V : Type} (E : V → V → Prop) (W : Set V) :
    (∃ U : Set V, Solid E U ∧ W ⊆ U) ↔
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ U : Set V, Solid E U ∧ x ∈ U ∧ y ∈ U := by
  constructor
  · rintro ⟨U,hU,sub⟩ x hx y hy _
    exact ⟨U,hU,sub hx,sub hy⟩
  intro pairs
  let R := {v | v ∈ W ∨ ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧
    ∃ U : Set V, Solid E U ∧ x ∈ U ∧ y ∈ U ∧ v ∈ U}
  refine ⟨R, ?_, fun _ h => Or.inl h⟩
  intro z paint law
  have known : ∀ x ∈ W, ∀ y ∈ W, some x ≠ z → some y ≠ z → paint x = paint y := by
    intro x hx y hy nx ny
    by_cases eq : x = y
    · rw [eq]
    obtain ⟨U,noCut,rx,ry⟩ := pairs _ hx _ hy eq
    have sub : U ⊆ R := fun v hv => Or.inr ⟨x,hx,y,hy,eq,U,noCut,rx,ry,hv⟩
    exact noCut _ _ (fun _ ha _ hb => law _ (sub ha) _ (sub hb)) x rx y ry nx ny
  have attach : ∀ v ∈ R, some v ≠ z → ∃ t ∈ W, some t ≠ z ∧ paint v = paint t := by
    rintro v (hv|⟨x,hx,y,hy,eq,U,noCut,rx,ry,hv⟩) nv
    · exact ⟨v,hv,nv,rfl⟩
    have sub : U ⊆ R := fun _ h => Or.inr ⟨x,hx,y,hy,eq,U,noCut,rx,ry,h⟩
    have join := noCut z paint (fun _ ha _ hb => law _ (sub ha) _ (sub hb)) v hv
    by_cases nx : some x = z
    · have ny : some y ≠ z := fun e => eq (Option.some.inj (nx.trans e.symm))
      exact ⟨y,hy,ny,join _ ry nv ny⟩
    exact ⟨x,hx,nx,join _ rx nv nx⟩
  intro a ha b hb na nb
  obtain ⟨x,hx,nx,ax⟩ := attach _ ha na
  obtain ⟨y,hy,ny,by'⟩ := attach _ hb nb
  exact ax.trans ((known x hx y hy nx ny).trans by'.symm)

end LevelWidthProof
