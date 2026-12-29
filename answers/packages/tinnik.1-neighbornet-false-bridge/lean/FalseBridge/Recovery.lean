module

public import FalseBridge.Closure

@[expose] public section

namespace FalseBridge

theorem anchored_exclusive {X ι : Type*} [DecidableEq X]
    (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i)) (r : X)
    (U : Finset X)
    (full : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, q i 0 = x ∧ q i 1 = y ∧ q i 2 = z ∧ q i 3 = r) :
    exclusive (anchored q p r) U := by
  intro x hx y hy z hz hxy hxz hyz h h'
  obtain ⟨i,h0,h1,h2,h3⟩ := full x hx y hy z hz hxy hxz hyz
  obtain ⟨_,_,hg,hs⟩ := hp i
  linarith only [hg, hs, h.1 i h0 h1 h2 h3, h'.2 i h0 h1 h2 h3]

theorem anchored_closed {X ι : Type*} [DecidableEq X]
    (q : ι → Fin 4 → X) (p : ι → Law) (r : X) (U A : Finset X) (hr : r ∉ A)
    (h : ∀ i, respects A (q i) (p i)) :
    pairClosed (anchored q p r) U A := by
  intro x hx y hy _ z _ hz
  constructor
  · intro i h0 h1 h2 h3
    apply (h i (by norm_num [blockHits,h0,h1,h2,h3,hx,hy,hz,hr])).1
    simp [h0,h1,hx,hy]
  · intro i h0 h1 h2 h3
    apply (h i (by norm_num [blockHits,h0,h1,h2,h3,hx,hy,hz,hr])).2.1
    simp [h0,h2,hx,hy]

theorem recover_by_pairs {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i))
    (r : X) (U A : Finset X)
    (full : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, q i 0 = x ∧ q i 1 = y ∧ q i 2 = z ∧ q i 3 = r)
    (hr : r ∉ U) (ha : A ⊆ U) (h2 : 2 ≤ A.card)
    (D : X → X → ℚ) (hD : matrix q p = D) :
    (∀ i, respects A (q i) (p i)) ↔
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pairClosure (anchored q p r) U x y = A ∧
        saturated q D A := by
  have he : saturated q D A ↔ ∀ i, respects A (q i) (p i) := by
    rw [← hD]
    exact (cut_characterization A q p hp).2
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have hc := anchored_closed q p r U A (fun h => hr (ha h)) h
    obtain ⟨y,hy,hyx,hcl⟩ := pair_generation _ U A
      (anchored_exclusive q p hp r U full) ha hc h2 x hx
    exact ⟨x,ha hx,y,ha hy,Ne.symm hyx,hcl,he.mpr h⟩
  · rintro ⟨_,_,_,_,_,_,hs⟩
    exact he.mp hs

theorem contraction_audit {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i))
    (internal bridge reported : Finset X → Prop)
    (faithful : ∀ A, internal A → (bridge A ↔ ∀ i, respects A (q i) (p i))) :
    (∀ A, internal A → (reported A ↔ bridge A)) ↔
      (∀ A, internal A → reported A → saturated q (matrix q p) A) ∧
      (∀ A, internal A → saturated q (matrix q p) A → reported A) := by
  have he (A) (ha : internal A) : saturated q (matrix q p) A ↔ bridge A :=
    (cut_characterization A q p hp).2.trans (faithful A ha).symm
  exact ⟨fun h => ⟨fun A ha x => (he A ha).mpr ((h A ha).mp x),
    fun A ha x => (h A ha).mpr ((he A ha).mp x)⟩,
    fun h A ha => ⟨fun x => (he A ha).mp (h.1 A ha x),
      fun x => h.2 A ha ((he A ha).mpr x)⟩⟩

end FalseBridge
