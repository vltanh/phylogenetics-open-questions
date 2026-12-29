module

public import FalseBridge.Cut

@[expose] public section

namespace FalseBridge

variable {X : Type*} [DecidableEq X]

private lemma grow_iff (P : X → X → X → Prop) (U A : Finset X) :
    grow P U A = A ↔ pairClosed P U A := by
  classical
  constructor
  · intro he x hx y hy hxy z hz hn
    by_contra h
    apply hn
    rw [← he]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hz, x, hx, y, hy, hxy, h⟩)
  · intro h
    refine Finset.Subset.antisymm ?_ Finset.subset_union_left
    intro z hz
    rcases Finset.mem_union.mp hz with ha | hb
    · exact ha
    obtain ⟨hu,x,hx,y,hy,hxy,hn⟩ := Finset.mem_filter.mp hb
    by_contra ha
    exact hn (h x hx y hy hxy z hu ha)

private lemma grow_le (P : X → X → X → Prop) (U A B : Finset X)
    (hab : A ⊆ B) (hc : pairClosed P U B) : grow P U A ⊆ B := by
  classical
  intro z hz
  rcases Finset.mem_union.mp hz with ha | hb
  · exact hab ha
  obtain ⟨hu,x,hx,y,hy,hxy,hn⟩ := Finset.mem_filter.mp hb
  by_contra ha
  exact hn (hc x (hab hx) y (hab hy) hxy z hu ha)

private lemma bounds_steps (P : X → X → X → Prop) (U A B : Finset X)
    (hab : A ⊆ B) (hc : pairClosed P U B) (n : ℕ) :
    A ⊆ closeSteps P U n A ∧ closeSteps P U n A ⊆ B := by
  induction n generalizing A with
  | zero => exact ⟨Finset.Subset.refl _, hab⟩
  | succ n ih =>
    have h := ih _ (grow_le P U A B hab hc)
    exact ⟨Finset.subset_union_left.trans h.1, h.2⟩

private lemma closed_steps (P : X → X → X → Prop) (U A : Finset X)
    (ha : A ⊆ U) (n : ℕ) (hn : U.card ≤ A.card + n) :
    pairClosed P U (closeSteps P U n A) := by
  have hu : pairClosed P U U := fun _ _ _ _ _ _ h h' => False.elim (h' h)
  induction n generalizing A with
  | zero =>
    have he : A = U := Finset.eq_of_subset_of_card_le ha (by omega)
    simpa [closeSteps, he] using hu
  | succ n ih =>
    rw [closeSteps]
    by_cases he : grow P U A = A
    · have hc := (grow_iff _ _ _).mp he
      rw [he]
      have h := bounds_steps P U A A (Finset.Subset.refl _) hc n
      rwa [Finset.Subset.antisymm h.2 h.1]
    · have hlt : A.card < (grow P U A).card := by
        apply Finset.card_lt_card
        exact ⟨Finset.subset_union_left, fun h => he
          (Finset.Subset.antisymm h Finset.subset_union_left)⟩
      exact ih _ (grow_le P U A U ha hu) (by omega)

theorem pair_closure {X : Type*} [DecidableEq X]
    (P : X → X → X → Prop) (U A : Finset X) (x y : X)
    (ha : A ⊆ U) (hc : pairClosed P U A) (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ pairClosure P U x y ∧ y ∈ pairClosure P U x y ∧
    pairClosure P U x y ⊆ A ∧ pairClosed P U (pairClosure P U x y) := by
  have hxy : ({x,y} : Finset X) ⊆ A := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have h := bounds_steps P U _ _ hxy hc U.card
  exact ⟨h.1 (by simp), h.1 (by simp), h.2,
    closed_steps P U _ (hxy.trans ha) U.card (by omega)⟩

theorem pair_laminar {X : Type*} [DecidableEq X]
    (P : X → X → X → Prop) (U A B : Finset X) (h : exclusive P U)
    (ha : A ⊆ U) (hb : B ⊆ U) (hc : pairClosed P U A) (hd : pairClosed P U B)
    (x : X) (hx : x ∈ A) (hx' : x ∈ B) : A ⊆ B ∨ B ⊆ A := by
  by_contra! hn
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hn.1
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hn.2
  have hxy : x ≠ y := fun e => hy' (e ▸ hx')
  have hxz : x ≠ z := fun e => hz' (e ▸ hx)
  have hyz : y ≠ z := fun e => hz' (e ▸ hy)
  exact h x (ha hx) y (ha hy) z (hb hz) hxy hxz hyz
    (hc x hx y hy hxy z (hb hz) hz') (hd x hx' z hz hxz y (ha hy) hy')

theorem pair_generation {X : Type*} [DecidableEq X]
    (P : X → X → X → Prop) (U A : Finset X) (h : exclusive P U)
    (ha : A ⊆ U) (hc : pairClosed P U A) (h2 : 2 ≤ A.card)
    (x : X) (hx : x ∈ A) :
    ∃ y ∈ A, y ≠ x ∧ pairClosure P U x y = A := by
  have hn : (A.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy, hm⟩ := Finset.exists_max_image (A.erase x)
    (fun t => (pairClosure P U x t).card) hn
  obtain ⟨hyx, hya⟩ := Finset.mem_erase.mp hy
  obtain ⟨hx', _, hs, ht⟩ := pair_closure P U A x y ha hc hx hya
  refine ⟨y,hya,hyx,Finset.Subset.antisymm hs ?_⟩
  intro z hz
  by_cases he : z = x
  · exact he.symm ▸ hx'
  obtain ⟨hx'',hz',hs',ht'⟩ := pair_closure P U A x z ha hc hx hz
  rcases pair_laminar P U _ _ h (hs'.trans ha) (hs.trans ha) ht' ht x hx'' hx' with h1 | h1
  · exact h1 hz'
  · have heq := Finset.eq_of_subset_of_card_le h1 (hm z (Finset.mem_erase.mpr ⟨he,hz⟩))
    rw [heq]
    exact hz'

end FalseBridge
