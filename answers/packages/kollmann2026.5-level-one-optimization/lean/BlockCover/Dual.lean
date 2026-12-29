module

public import BlockCover.Bits

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {Ω Δ : Type} {a b m n : ℕ} {F G : Requests Ω}

def Dual (F : Requests Ω) (a m : ℕ) : Prop :=
  ∃ (slot : Ω → Slot a m) (d : Ω → Dir),
    (∀ i u, ∃ f ∈ F, ∀ w, f w → slot w = i ∧ allows (d w) u) ∧
    (∀ k, ∃ g ∈ F, ∀ w, g w → (slot w).2 = k ∧ d w ≠ none)

lemma Dual.via (u : Dual F a m) (f : Δ → Ω) : Dual (F.via f) a m := by
  obtain ⟨s,d,p,q⟩ := u
  refine ⟨s ∘ f,d ∘ f,?_,?_⟩
  · intro i k
    obtain ⟨g,w,h⟩ := p i k
    exact ⟨_,⟨_,w,rfl⟩,fun v => h (f v)⟩
  intro k
  obtain ⟨g,w,h⟩ := q k
  exact ⟨_,⟨_,w,rfl⟩,fun v => h (f v)⟩

lemma Dual.cost (u : Dual F a m) (v : Dual G b n) :
    (F.both G).Cost (productValue a m b n) := by
  obtain ⟨s,d,p,q⟩ := u
  obtain ⟨r,t,g,h⟩ := v
  intro W cover
  let key (w) := (s w,r w)
  let code (w) := (d w,t w)
  let rows (i) := W.filter fun w => key w = i
  let cells (i) := (rows i).image code
  have atKey (w) (e : w ∈ W) : code w ∈ cells (s w,r w) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨e,rfl⟩)
  have hit (f) (i : f ∈ F) (j) (k : j ∈ G) : ∃ w ∈ W, f w ∧ j w := cover _ ⟨_,i,_,k,rfl⟩
  have cap : ∑ i, (cells i).card ≤ W.card := by
    have e : ∑ i, (rows i).card = W.card := by
      simp [rows,sum_card_fiberwise_eq_card_filter]
    exact (sum_le_sum (fun i _ => show (cells i).card ≤ (rows i).card from card_image_le)).trans e.le
  refine le_trans (baseline cells ?_ ?_ ?_) cap
  · intro i j x y
    obtain ⟨f,k,e⟩ := p i x
    obtain ⟨z,l,o⟩ := g j y
    obtain ⟨w,m,a,b⟩ := hit f k z l
    obtain ⟨rfl,u⟩ := e w a
    obtain ⟨rfl,v⟩ := o w b
    exact ⟨_,atKey _ m,u,v⟩
  · intro i k x
    obtain ⟨f,w,e⟩ := p i x
    obtain ⟨z,l,o⟩ := h k
    obtain ⟨j,m,a,b⟩ := hit f w z l
    obtain ⟨rfl,u⟩ := e j a
    obtain ⟨rfl,v⟩ := o j b
    exact ⟨(r j).1,mem_filter.mpr ⟨mem_univ _,_,atKey j m,u,v⟩⟩
  intro k j y
  obtain ⟨f,w,e⟩ := q k
  obtain ⟨z,l,o⟩ := g j y
  obtain ⟨i,m,a,b⟩ := hit f w z l
  obtain ⟨rfl,u⟩ := e i a
  obtain ⟨rfl,v⟩ := o i b
  exact ⟨(s i).1,mem_filter.mpr ⟨mem_univ _,_,atKey i m,u,v⟩⟩

def Primal (F : Requests Ω) (a m : ℕ) : Prop :=
  2 ≤ a ∧
  ∃ (regular : Slot a m → Ω) (spare : Slot (a-2) m → Ω) (extra : Fin m → Bool → Bool → Ω),
    ∀ f ∈ F, ((∃ i, f (regular i)) ∧ ((∃ i, f (spare i)) ∨ (∃ k u v, f (extra k u v)))) ∨
      ∃ k, ∀ u v, f (extra k u v)

abbrev Pairs (a m b n : ℕ) :=
  Key a m b n ⊕ (Slot (a-2) m × Fin n) ⊕ (Fin m × Slot (b-2) n) ⊕
    (Fin m × Fin n × Bool × Bool)

lemma size (u : 2 ≤ a) (v : 2 ≤ b) : Fintype.card (Pairs a m b n) = productValue a m b n := by
  simp [productValue,Pairs,Key,Slot]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  simp only [Nat.add_sub_cancel_left]
  ring

end Layers
end
end BlockCover
