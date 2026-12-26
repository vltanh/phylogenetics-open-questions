module

public import SplitRecall.HiddenBlock
public import SplitRecall.Graph

open scoped Classical

@[expose] public section

namespace SplitRecall.Latent

open Finset



variable {h : ℕ} {A : Type*}


variable {r p : ℕ}
open Vertex

def swap (bits : Fin r → Bool) (b : Slot r) : Slot r := (b.1 != bits b.2,b.2)

@[simp] theorem swap_twice (bits : Fin r → Bool) (b : Slot r) : swap bits (swap bits b) = b := by
  rcases b with ⟨b,i⟩
  cases b <;> cases g : bits i <;> simp [swap,g]

theorem swap_inj (bits : Fin r → Bool) : Function.Injective (swap bits) :=
  Function.LeftInverse.injective (swap_twice bits)

abbrev Location (r p h : ℕ) := Fin (p+2*r+1) ⊕ Fin (p+4) ⊕ Slot r × Address h

def edge (bits : Fin r → Bool) : Location r p h → Vertex r p h × Vertex r p h
  | .inl i => (.spine i.castSucc,.spine i.succ)
  | .inr (.inl j) => (.spine (anchor r j),.tip j)
  | .inr (.inr (b,i)) =>
    (above (.spine (slot p bits b)) (.marker (swap bits b)) i,.marker (swap bits b) i)

theorem edge_mem (bits : Fin r → Bool) (l : Location r p h) :
    parentChild (edge bits l).1 (edge bits l).2 := by
  rcases l with i|j|⟨b,⟨⟨_|d,k⟩,i⟩⟩
  · rfl
  · rfl
  · exact ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

theorem edge_inj (bits : Fin r → Bool) :
    Function.Injective (edge (p := p) (h := h) bits) := by
  rintro (i|j|⟨b,x⟩) (i'|j'|⟨b',x'⟩) e <;> have h := congrArg Prod.snd e <;>
    simp [edge] at h ⊢
  · exact h
  · exact h
  exact ⟨swap_inj _ h.1,h.2⟩

theorem edge_sur (bits : Fin r → Bool) (u v : Vertex r p h) (k : parentChild u v) :
    ∃ l, edge bits l = (u,v) := by
  have hx : ∃ l : Location r p h, (edge bits l).2 = v := by
    cases v with
    | spine i =>
      cases i using Fin.cases with
      | zero => exact False.elim (Root_ne k rfl)
      | succ i => exact ⟨.inl i,rfl⟩
    | tip i => exact ⟨.inr (.inl i),rfl⟩
    | marker b i => exact ⟨.inr (.inr (swap bits b,i)),by simp [edge]⟩
  obtain ⟨l,rfl⟩ := hx
  exact ⟨l,Prod.ext (parent_unique (edge_mem bits l) k) rfl⟩

def latent (bits : Fin r → Bool) (A : Type*) (p h : ℕ) :
    (Vertex r p h → A) ≃
      (Fin (p+2*r+2) → A) × (Fin (p+4) → A) × (Slot r → Address h → A) :=
  { toFun := fun x => (x ∘ spine,x ∘ tip,fun b => x ∘ marker (swap bits b))
    invFun := fun w v => match v with
      | .spine i => w.1 i
      | .tip i => w.2.1 i
      | .marker b i => w.2.2 (swap bits b) i
    left_inv := by
      intro x; funext v
      cases v <;> simp
    right_inv := by
      intro w; ext <;> simp }

theorem edge_weight (pi : A → ℝ) (P : A → A → ℝ)
    (bits : Fin r → Bool) (x : Vertex r p h → A) :
    pi (x root) * ∏ e ∈ edges r p h, P (x e.1) (x e.2) =
    spineLaw pi P (p+2*r+1) (x ∘ spine) *
      ((∏ j : Fin (p+4), P (x (.spine (anchor r j))) (x (.tip j))) *
      ∏ b, blockWeight P (x (.spine (slot p bits b))) (x ∘ marker (swap bits b))) := by
  have t : (∏ l : Location r p h, P (x (edge bits l).1) (x (edge bits l).2)) =
      ∏ e ∈ edges r p h, P (x e.1) (x e.2) := by
    refine prod_nbij (edge bits) (fun l _ => mem_filter.mpr ⟨mem_univ _,edge_mem _ _⟩)
      (edge_inj _).injOn ?_ (fun _ _ => rfl)
    rintro ⟨u,v⟩ h
    obtain ⟨l,e⟩ := edge_sur bits u v (mem_filter.mp h).2
    exact ⟨l,mem_univ _,e⟩
  rw [← t,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,
    spineLaw,mul_assoc]
  have w (b : Slot r) (i : Address h) :
      x (above (.spine (slot p bits b)) (marker (swap bits b)) i) =
        above (x (.spine (slot p bits b))) (x ∘ marker (swap bits b)) i := by
    unfold above; cases parentIdx i <;> rfl
  simp only [edge,blockWeight,w,Function.comp_apply,root]
  rfl

end SplitRecall.Latent
