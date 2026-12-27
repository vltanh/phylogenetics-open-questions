module

public import BlockCover.Classify

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {Ω : Type} {F : Requests Ω} {m n l : ℕ}

def Grid (F : Requests Ω) (a l : ℕ) : Prop :=
  1 < a ∧ 1 < l ∧
    ∃ (R : Fin a → Fin l → Ω) (H : Fin a → Fin l → Bool → Ω),
    ∀ f ∈ F, (∃ i k, f (R i k) ∧ ((∀ t, f (R i t)) ∨ ∃ b, f (H i k b))) ∨
      ∃ k, ∀ i b, f (H i k b)

lemma reserve (u : 1 < m) (v : 1 < n) (w : 1 < l)
    (R : Fin m → Fin n → Fin l → Ω)
    (H : Fin m → Fin n → Fin l → Bool → Ω)
    (p : ∀ f ∈ F, (∃ i j k, f (R i j k) ∧
        ((∀ t, f (R i j t)) ∨ ∃ b, f (H i j k b))) ∨
      ∃ k, ∀ i j b, f (H i j k b)) : Primal F (m*n) l ∧ Grid F (m*n) l := by
  obtain ⟨e,z⟩ := zigzag u w
  let j (b : Bool) : Fin n := if b then ⟨1,v⟩ else ⟨0,by omega⟩
  let special (k : Fin l) (b : Bool) := (e k, j b)
  let free (k) := univ \ (univ.image (special k))
  have size (k) : (free k).card = m*n-2 := by
    have inj : Function.Injective (special k) := by
      intro a b h
      cases a <;> cases b <;> simp_all [special,j,Fin.ext_iff]
    rw [show free k = _ from rfl,card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ inj]
    simp
  let σ : Fin (m*n) ≃ Fin m × Fin n := Fintype.equivOfCardEq (by simp)
  constructor
  case right =>
    refine ⟨by nlinarith, w,fun i => R (σ i).1 (σ i).2,fun i => H (σ i).1 (σ i).2,?_⟩
    intro f g
    rcases p f g with ⟨i,j₀,k,a,b⟩|⟨k,r⟩
    · exact Or.inl ⟨σ.symm (i,j₀),k,by simpa using And.intro a b⟩
    exact Or.inr ⟨k,fun _ _ => r _ _ _⟩
  let τ (k) : Fin (m*n-2) ≃ ↥(free k) := Fintype.equivOfCardEq (by simp [size])
  let spare (t : Slot (m*n-2) l) :=
    R (τ t.2 t.1).val.1 (τ t.2 t.1).val.2 t.2
  refine ⟨by nlinarith,fun i => R (σ i.1).1 (σ i.1).2 i.2,spare,
    fun k a b => H (e k) (j a) k b,?_⟩
  intro f g
  rcases p f g with ⟨i,j₀,k,a,b⟩|⟨k,r⟩
  · have run (t) (d : f (R i j₀ t)) (no : ∀ u, special t u ≠ (i,j₀)) :
        ∃ q, f (spare q) := by
      have h : (i,j₀) ∈ free t := by simp [free,(no true).symm,(no false).symm]
      obtain ⟨v,e⟩ := (τ t).surjective ⟨(i,j₀),h⟩
      exact ⟨(v,t),by simpa [spare,e] using d⟩
    refine Or.inl ⟨⟨(σ.symm (i,j₀),k),by simpa using a⟩,?_⟩
    rcases b with b|⟨b,c⟩
    · obtain ⟨t,n⟩ := z i
      exact Or.inl (run t (b t) (fun u eq => n (congrArg Prod.fst eq)))
    by_cases hit : ∃ u, special k u = (i,j₀)
    · obtain ⟨u,a⟩ := hit
      obtain ⟨rfl,rfl⟩ := (show e k = i ∧ j u = j₀ from Prod.mk.inj a)
      exact Or.inr ⟨k,u,b,c⟩
    exact Or.inl (run k a (not_exists.mp hit))
  exact Or.inr ⟨k,fun i b => r _ _ _⟩

end Layers
end
end BlockCover
