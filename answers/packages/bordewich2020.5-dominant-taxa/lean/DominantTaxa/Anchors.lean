module

public import DominantTaxa.Restore

@[expose] public section
namespace DominantTaxa

noncomputable section

open Finset

theorem ordered_collision {P : Table} {X C : Nodes} {z : ℕ} {M : Template}
    {s o f : ℕ → ℕ} (p : Fits P X M s o)
    (inc : C ⊆ X) (last : z ∈ X) (ord : Set.InjOn f C)
    (req : ∀ a ∈ C, ∀ b ∈ C, f a < f b → P b z a)
    (many : (X.image s).card < C.card) :
    ∃ a ∈ C, ∃ b ∈ C, f a < f b ∧ s a = s b ∧ o a < o b := by
  obtain ⟨a,i,b,j,n,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to many
    (show Set.MapsTo s C (X.image s) from fun _ t => mem_image_of_mem _ (inc t))
  rcases lt_or_gt_of_ne (fun eq => n (ord i j eq) : f a ≠ f b) with u|u
  · exact ⟨a,i,b,j,u,h,(p.2 _ (inc j) _ last _ (inc i) (req a i b j u)).2.1 h.symm⟩
  exact ⟨b,j,a,i,u,h.symm,(p.2 _ (inc i) _ last _ (inc j) (req b j a i u)).2.1 h⟩

theorem suppress_member {P : Table} {X : Nodes} {a b : ℕ} {M : Template} {s o : ℕ → ℕ}
    (p : Fits P X M s o) (j : b ∈ X) (n : a ≠ b) (e : s a = s b) :
    Fits P (X.erase a) M s o ∧ (X.erase a).image s = X.image s := by
  have m := erase_subset a X
  refine ⟨⟨fun x i y l => p.1 x (m i) y (m l),
    fun x i y l z o => p.2 x (m i) y (m l) z (m o)⟩,?_⟩
  refine Subset.antisymm (image_subset_image m) ?_
  intro v hv
  obtain ⟨x,i,rfl⟩ := mem_image.mp hv
  by_cases h : x = a
  · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨n.symm,j⟩,by rw [h,e]⟩
  exact mem_image_of_mem _ (mem_erase.mpr ⟨h,i⟩)

theorem first_bottom {P : Table} {X : Nodes} {x : ℕ} {M : Template} {s o f : ℕ → ℕ}
    (d : Dense P X) (p : Fits P X M s o) (b : Bottom X s o f)
    (i : x ∈ X) (u : x ≠ f (s x)) :
    AnchorCandidate P X x (f (s x)) ∧
      ∀ y ∈ X, AnchorCandidate P X x y → s x ≤ s y := by
  obtain ⟨j,e,le⟩ := b _ i
  have ne := fun h => u (p.1 _ i _ j e.symm h)
  have lt := lt_of_le_of_ne le ne
  refine ⟨fun z l h => (not_lt_of_ge le) ((p.2 _ i _ l _ j h).2.1 e.symm),?_⟩
  intro y l h
  by_contra! g
  have m : x ≠ y := by rintro rfl; omega
  have n : f (s x) ≠ y := by intro r; rw [← r,e] at g; omega
  rcases d.2.2 _ i _ j _ l u m n with t|t|t
  · exact h _ j t
  · exact (not_lt_of_ge le) ((p.2 _ i _ l _ j t).2.1 e.symm)
  have t' := (p.2 _ j _ l _ i t).1
  rw [e] at t'
  exact (not_le.mpr g) (M.order _ _ t')

theorem position_test {P : Table} {X : Nodes} {x y : ℕ} {M : Template} {s o f : ℕ → ℕ}
    (d : Dense P X) (p : Fits P X M s o) (b : Bottom X s o f)
    (i : x ∈ X) (j : y ∈ X) (e : s x = s y) (n : x ≠ y)
    (u : x ≠ f (s x)) (v : y ≠ f (s x)) :
    o x < o y ↔ P y (f (s x)) x := by
  obtain ⟨l,g,le⟩ := b _ i
  constructor
  · intro lt
    rcases d.2.2 _ i _ j _ l n u v with h|h|h
    · exact False.elim ((not_lt_of_ge le) ((p.2 _ i _ j _ l h).2.1 g.symm))
    · exact False.elim ((not_lt_of_ge lt.le) ((p.2 _ i _ l _ j h).2.1 e))
    exact h
  exact fun h => (p.2 _ j _ l _ i h).2.1 e.symm

end

end DominantTaxa
