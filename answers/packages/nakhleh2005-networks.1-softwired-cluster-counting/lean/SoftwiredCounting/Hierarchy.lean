module

public import SoftwiredCounting.HierarchyDefs

@[expose] public section

namespace SoftwiredCounting

theorem subtree_mem {V X : Type} [PartialOrder V] [Fintype X] (leaf : X → V)
    (v : V) (i : X) : i ∈ subtree leaf v ↔ v ≤ leaf i := by
  classical
  simp [subtree]

theorem subtree_order {V X : Type} [PartialOrder V] [Fintype X] (leaf : X → V)
    (H : Hierarchy leaf) (u v : V) : subtree leaf v ⊆ subtree leaf u ↔ u ≤ v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := H.inhabited v
    have hu := (subtree_mem leaf u i).mp (h ((subtree_mem leaf v i).mpr hi))
    rcases H.chain u v i hu hi with h₀|h₀
    · exact h₀
    by_contra hn
    obtain ⟨j,hv,hj⟩ := H.fork v u (lt_of_le_not_ge h₀ hn)
    exact hj ((subtree_mem leaf u j).mp (h ((subtree_mem leaf v j).mpr hv)))
  · intro h i hi
    exact (subtree_mem leaf u i).mpr (h.trans ((subtree_mem leaf v i).mp hi))

theorem subtree_injective {V X : Type} [PartialOrder V] [Fintype X] (leaf : X → V)
    (H : Hierarchy leaf) : Function.Injective (subtree leaf) := by
  intro u v h
  exact le_antisymm ((subtree_order _ H u v).mp (by rw [h]))
    ((subtree_order _ H v u).mp (by rw [h]))

theorem hierarchy_key {V W X : Type} [PartialOrder V] [PartialOrder W]
    [Fintype V] [Fintype W] [Fintype X] (f : X → V) (g : X → W)
    (H : Hierarchy f) (J : Hierarchy g) :
    treeKey f = treeKey g ↔ ∃ e : V ≃o W, ∀ i, e (f i) = g i := by
  classical
  constructor
  · intro h
    have pair (u : V) : ∃ v, subtree g v = subtree f u := by
      have h₀ : subtree f u ∈ treeKey g := h ▸
        (show subtree f u ∈ treeKey f from Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simpa [treeKey] using h₀
    choose p hp using pair
    have hij : Function.Injective p := by
      intro u v huv
      exact subtree_injective f H (by rw [← hp u, ← hp v, huv])
    have hs : Function.Surjective p := by
      intro w
      have hw : subtree g w ∈ treeKey f := by
        rw [h]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hw
      exact ⟨u,subtree_injective g J ((hp u).trans hu)⟩
    have ho (u v : V) : p u ≤ p v ↔ u ≤ v := by
      rw [← subtree_order g J, hp, hp, subtree_order f H]
    refine ⟨⟨Equiv.ofBijective p ⟨hij,hs⟩, fun {u v} => ho u v⟩, fun i => ?_⟩
    change p (f i) = g i
    have hle : p (f i) ≤ g i := by
      rw [← subtree_mem, hp, subtree_mem]
    obtain ⟨v,hv⟩ := hs (g i)
    rw [← hv] at hle ⊢
    exact congrArg p (H.terminal i v ((ho _ _).mp hle)).symm
  · rintro ⟨e,he⟩
    have hpair (u : V) : subtree g (e u) = subtree f u := by
      ext i
      rw [subtree_mem,subtree_mem,← he, e.le_iff_le]
    ext C
    simp only [treeKey,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e u,hpair u⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,rfl⟩ := e.surjective v
      exact ⟨u,(hpair u).symm⟩

theorem distinct_count {α β : Type} [DecidableEq β] (S : Finset α) (key : α → β) :
    (∑ i ∈ S, (multiplicity S key (key i) : ℚ)⁻¹) = ((S.image key).card : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := S) (t := S.image key) (g := key)
    (fun _ hi => Finset.mem_image_of_mem _ hi) (fun x => (multiplicity S key x : ℚ)⁻¹)]
  calc
    _ = ∑ _x ∈ S.image key, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have hp : 0 < (S.filter (fun j => key j = key i)).card :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
      rw [Finset.sum_const,nsmul_eq_mul]
      unfold multiplicity
      exact mul_inv_cancel₀ (by exact_mod_cast hp.ne' :
        ((S.filter fun j => key j = key i).card : ℚ) ≠ 0)
    _ = _ := by simp

end SoftwiredCounting
