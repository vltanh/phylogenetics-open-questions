module

public import BlockCover.Projection

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

abbrev Requests (Ω : Type) := Set (Ω → Prop)

namespace Requests
variable {Ω Δ : Type} {a b c : Requests Ω} {m n : ℕ} {p q : Prop}

def Cost (a : Requests Ω) (n : ℕ) : Prop :=
  ∀ W : Finset Ω, (∀ f ∈ a, ∃ w ∈ W, f w) → n ≤ W.card

def Separate (a : Requests Ω) (n : ℕ) : Prop :=
  ∃ f : Fin n → Ω → Prop, (∀ i, f i ∈ a) ∧ ∀ w i j, f i w → f j w → i = j

structure Bound (a : Requests Ω) (n : ℕ) (p : Prop) : Prop where
  cost : a.Cost n
  sep : p → a.Separate n

def Refines (b a : Requests Ω) := ∀ f ∈ a, ∃ g ∈ b, ∀ w, g w → f w

def both (a b : Requests Ω) : Requests Ω :=
  {f | ∃ g ∈ a, ∃ h ∈ b, f = fun w => g w ∧ h w}

def via (a : Requests Ω) (k : Δ → Ω) : Requests Δ :=
  {g | ∃ f ∈ a, g = f ∘ k}

def gate (a : Requests Ω) (r : Ω → Prop) : Requests Ω :=
  {g | ∃ f ∈ a, g = fun w => r w ∧ f w}

def Apart (a b : Requests Ω) := ∀ f ∈ a, ∀ g ∈ b, ∀ w, f w → g w → False

lemma Separate.bound (s : a.Separate n) : a.Bound n p := by
  refine ⟨?_,fun _ => s⟩
  intro W h
  obtain ⟨f,e,u⟩ := s
  choose k t r using fun i => h _ (e i)
  have z : Function.Injective (fun i => (⟨k i,t i⟩ : W)) := by
    intro i j w
    have g : k i = k j := congrArg Subtype.val w
    exact u _ _ _ (g ▸ r i) (r j)
  simpa using Fintype.card_le_of_injective _ z

lemma Bound.refine (h : a.Bound n p) (d : b.Refines a) : b.Bound n p := by
  constructor
  · intro W c
    apply h.cost W
    intro f u
    obtain ⟨g,v,k⟩ := d _ u
    obtain ⟨w,i,j⟩ := c _ v
    exact ⟨_,i,k _ j⟩
  intro z
  obtain ⟨f,e,u⟩ := h.sep z
  choose g v k using fun i => d _ (e i)
  exact ⟨g,v,fun w i j b c => u w i j (k i _ b) (k j _ c)⟩

lemma Bound.weaken (h : a.Bound n p) (i : q → p) : a.Bound n q :=
  ⟨h.cost,h.sep ∘ i⟩

lemma Bound.via (h : a.Bound n p) (k : Δ → Ω) : (a.via k).Bound n p := by
  constructor
  · intro W t
    refine le_trans (h.cost (W.image k) ?_) card_image_le
    intro f e
    obtain ⟨w,m,r⟩ := t _ ⟨f,e,rfl⟩
    exact ⟨_,mem_image_of_mem _ m,r⟩
  intro z
  obtain ⟨f,e,u⟩ := h.sep z
  exact ⟨fun i => f i ∘ k,fun i => ⟨_,e i,rfl⟩,fun w => u (k w)⟩

lemma Bound.gate (h : a.Bound n p) (r : Ω → Prop) : (a.gate r).Bound n p :=
  h.refine (fun f e => ⟨_,⟨f,e,rfl⟩,fun _ l => l.2⟩)

lemma Separate.make {A : Type} [Fintype A] (f : A → Ω → Prop) (e : ∀ i, f i ∈ a)
    (u : ∀ w i j, f i w → f j w → i = j) (z : Fintype.card A = n) : a.Separate n := by
  let k := Fintype.equivFinOfCardEq z
  exact ⟨fun i => f (k.symm i),fun _ => e _,fun w i j t r =>
    k.symm.injective (u w _ _ t r)⟩

lemma Bound.add (h : a.Bound m p) (k : b.Bound n p) (d : a.Apart b) :
    Requests.Bound (a ∪ b) (m+n) p := by
  constructor
  · intro W t
    let U := W.filter fun w => ∃ f ∈ a, f w
    have u : m ≤ U.card := by
      apply h.cost
      intro f e
      obtain ⟨w,r,z⟩ := t f (Or.inl e)
      exact ⟨_,mem_filter.mpr ⟨r,f,e,z⟩,z⟩
    have v : n ≤ (W \ U).card := by
      apply k.cost
      intro g l
      obtain ⟨w,r,z⟩ := t g (Or.inr l)
      refine ⟨w,mem_sdiff.mpr ⟨r,?_⟩,z⟩
      intro a
      obtain ⟨f,e,i⟩ := (mem_filter.mp a).2
      exact d _ e _ l w i z
    have z := card_sdiff_add_card_eq_card (show U ⊆ W from filter_subset _ _)
    omega
  intro j
  obtain ⟨f,e,u⟩ := h.sep j
  obtain ⟨g,l,v⟩ := k.sep j
  refine Separate.make (Sum.elim f g) ?_ ?_ (by simp)
  · rintro (i|i)
    · exact Or.inl (e i)
    exact Or.inr (l i)
  rintro w (i|i) (k|k) r t
  · exact congrArg Sum.inl (u w i k r t)
  · exact (d _ (e i) _ (l k) w r t).elim
  · exact (d _ (e k) _ (l i) w t r).elim
  exact congrArg Sum.inr (v w i k r t)

lemma slices (W : Finset Ω) (g : Fin n → Ω → Prop)
    (d : ∀ w i j, g i w → g j w → i = j)
    (u : ∀ i, m ≤ (W.filter (g i)).card) : m*n ≤ W.card := by
  let U := fun i => W.filter (g i)
  have a : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint U := by
    intro i _ j _ e
    exact disjoint_left.mpr fun w b c => e (d _ i j (mem_filter.mp b).2 (mem_filter.mp c).2)
  calc
    _ = ∑ _ : Fin n, m := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, (U i).card := sum_le_sum (fun i _ => u i)
    _ = (univ.biUnion U).card := (card_biUnion a).symm
    _ ≤ W.card := card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)

lemma Cost.product (h : a.Cost m) (k : b.Separate n) : (a.both b).Cost (m*n) := by
  intro W t
  obtain ⟨g,l,v⟩ := k
  apply slices W g v
  intro i
  apply h
  intro f e
  obtain ⟨w,r,z,y⟩ := t _ ⟨f,e,g i,l i,rfl⟩
  exact ⟨_,mem_filter.mpr ⟨r,y⟩,z⟩

lemma Bound.mul (h : a.Bound m p) (k : b.Bound n q) (d : p ∨ q) :
    (a.both b).Bound (m*n) (p ∧ q) := by
  constructor
  · rcases d with e|e
    · rw [mul_comm]
      apply Bound.cost (p := False)
      refine Bound.refine (a := b.both a) ⟨k.cost.product (h.sep e),False.elim⟩ ?_
      rintro _ ⟨f,t,g,u,rfl⟩
      exact ⟨_,⟨g,u,f,t,rfl⟩,fun _ z => z.symm⟩
    exact h.cost.product (k.sep e)
  rintro ⟨u,v⟩
  obtain ⟨f,e,s⟩ := h.sep u
  obtain ⟨g,l,t⟩ := k.sep v
  refine Separate.make (fun i : Fin m × Fin n => fun w => f i.1 w ∧ g i.2 w)
    (fun i => ⟨_,e _,_,l _,rfl⟩) ?_ (by simp)
  exact fun w i j a b => Prod.ext (s _ _ _ a.1 b.1) (t _ _ _ a.2 b.2)

end Requests
end
end BlockCover
