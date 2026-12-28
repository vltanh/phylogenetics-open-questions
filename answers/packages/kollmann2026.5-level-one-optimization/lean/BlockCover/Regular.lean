module

public import BlockCover.Reserve

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {B X Y Z : Network} {x y z m n l : ℕ}

lemma regular (d : Triple B x X y Y z Z) (p : Table B x y z false)
    (faces : Faces B x y z) (a : Supply X m) (b : Supply Y n) (h : Supply Z l)
    (u : 1 < m) (v : 1 < n) (w : 1 < l) :
    Primal (tasks (triple B x X y Y z Z) true) (m*n) l ∧
      Grid (tasks (triple B x X y Y z Z) true) (m*n) l := by
  obtain ⟨f,ff,fi⟩ := a.plan
  obtain ⟨g,gg,gj⟩ := b.plan
  obtain ⟨k,kk,kl⟩ := h.plan
  let angle (i : Fin m) (j : Fin n) :=
    if i.val = 0 ↔ j.val = 0 then Turn.a else Turn.b
  choose S m₀ served using p.pick
  obtain ⟨P,p₀,p₁⟩ := faces.cover
  choose R okR r using fun i j t =>
    d.build (m₀ (angle i j)) (ff i) (gg j) (kk t)
  choose H okH e using fun i j t b =>
    d.build (p₀ b).1 (ff i) (gg j) (kk t)
  apply reserve u v w (fun i j t => ⟨_,okR i j t⟩) (fun i j t b => ⟨_,okH i j t b⟩)
  rintro _ ⟨M,q,rfl⟩
  obtain ⟨T,U,V,W,t,a₀,b₀,c₀,rfl⟩ := d.include_cases q
  obtain ⟨i,i₀⟩ := fi _ a₀
  obtain ⟨j,j₀⟩ := gj _ b₀
  obtain ⟨l,l₀⟩ := kl _ c₀
  by_cases either' : x ∈ T.leaves ∨ y ∈ T.leaves
  · have rot : ∃ I J, Serves false x y z T (angle I J) ∧
        (x ∈ T.leaves → I = i) ∧ (y ∈ T.leaves → J = j) := by
      by_cases ax : x ∈ T.leaves
      · by_cases by' : y ∈ T.leaves
        · exact ⟨i,j,by unfold angle;split <;> simp [Serves,ax,by'],fun _ => rfl,fun _ => rfl⟩
        let J : Fin n := if i.val = 0 then ⟨0,b.pos⟩ else ⟨1,v⟩
        have f : angle i J = Turn.a := by by_cases r : i.val = 0 <;> simp [angle,J,r]
        exact ⟨i,J,by simp [f,Serves,ax],fun _ => rfl,by simp [by']⟩
      let I : Fin m := if j.val = 0 then ⟨1,u⟩ else ⟨0,a.pos⟩
      have f : angle I j = Turn.b := by by_cases r : j.val = 0 <;> simp [angle,I,r]
      exact ⟨I,j,by simp [f,Serves,either'.resolve_left ax],by simp [ax],fun _ => rfl⟩
    obtain ⟨I,J,fit,bx,cy⟩ := rot
    have reg (s) (z₀ : z ∈ T.leaves → s = l) :=
      r I J s _ _ _ _ t a₀ b₀ c₀ true (served _ _ t fit)
        (fun h => by rwa [bx h]) (fun h => by rwa [cy h]) (fun h => by rwa [z₀ h])
    refine Or.inl ⟨I,J,l,reg l (fun _ => rfl),?_⟩
    by_cases z₀ : z ∈ T.leaves
    · obtain ⟨i,p⟩ := p₁ _ t z₀
      exact Or.inr ⟨i,e I J l i _ _ _ _ t a₀ b₀ c₀ true p
        (fun h => by rwa [bx h]) (fun h => by rwa [cy h]) (fun _ => l₀)⟩
    exact Or.inl fun s => reg s (by simp [z₀])
  have sub : T.leaves ⊆ {z} := by
    intro v hv
    have g := t.leaves hv
    rw [p.labels,mem_insert,mem_insert] at g
    grind
  have z₀ : T = tip z := by
    have a := (t.tree d.top).small ((card_le_card sub).trans (by simp))
    have b : T.root = z := by simpa [empty_leaves a] using sub
    exact Network.ext b a
  refine Or.inr ⟨l,?_⟩
  intro i j b
  exact e i j l b _ _ _ _ t a₀ b₀ c₀ true
    (by rw [z₀,reduced_tip];exact fun _ => (p₀ b).2)
    (fun x => (either' (.inl x)).elim) (fun y => (either' (.inr y)).elim) (fun _ => l₀)

end Layers
end
end BlockCover
