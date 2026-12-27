module

public import FixedLeafSymmetry.Tier

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

variable {X : Type}

def point (a x : X) : ℕ := if a = x then 1 else 0

@[simp] theorem point_self (x : X) : point x x = 1 := by simp [point]

theorem point_ne {a x : X} (h : a ≠ x) : point a x = 0 := by simp [point, h]

variable [Fintype X]

@[simp] theorem sum_point (x : X) : ∑ y, point x y = 1 := by simp [point]

theorem pair_shape {f : X → ℕ} {x y : X} (h : ∑ i, f i ≤ 2)
    (hx : 0 < f x) (hy : 0 < f y) (hne : x ≠ y) :
    (∑ i, f i) = 2 ∧ (∀ i, f i = point x i + point y i) := by
  have le (i : X) (_ : i ∈ (univ : Finset X)) : point x i + point y i ≤ f i := by
    by_cases e : x = i
    · subst i
      simp [point_ne hne.symm]; omega
    by_cases d : y = i
    · subst i
      simp [point_ne e]; omega
    simp [point_ne e, point_ne d]
  have he : (∑ i, (point x i + point y i)) = ∑ i, f i :=
    le_antisymm (sum_le_sum le) (by simpa [sum_add_distrib] using h)
  exact ⟨by rw [← he]; simp [sum_add_distrib], fun i =>
    ((sum_eq_sum_iff_of_le le).mp he i (mem_univ _)).symm⟩

theorem row_le (G : Net n) (x : G.V) : ∑ i, G.w x i ≤ 2 := by
  rw [G.row]; cases G.K x <;> simp [Kind.out]

theorem col_le (G : Net n) (x : G.V) : ∑ i, G.w i x ≤ 2 := by
  rw [G.col]; cases G.K x <;> simp [Kind.inn]

theorem Iso.root_fixed (e : G.Iso G) {x} (h : G.K x = .root) : e.f x = x :=
  G.stem.unique ((e.kind _).trans h) h

theorem Iso.leaf_fixed (e : G.Iso G) {x i} (h : G.K x = .leaf i) : e.f x = x :=
  (G.leaves i).unique ((e.kind _).trans h) h

theorem Iso.parent (e : G.Iso G) {x} (h : e.f x ≠ x) : ∃ y, 0 < G.w y x := by
  have hne : ∑ i, G.w i x ≠ 0 := by
    rw [G.col]
    cases hk : G.K x <;> simp [Kind.inn]
    exact (h (e.root_fixed hk)).elim
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ⟨y, Nat.pos_of_ne_zero hy⟩

theorem Iso.child (e : G.Iso G) {x} (h : e.f x ≠ x) : ∃ y, 0 < G.w x y := by
  have hne : ∑ i, G.w x i ≠ 0 := by
    rw [G.row]
    cases hk : G.K x <;> simp [Kind.out]
    exact (h (e.leaf_fixed hk)).elim
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ⟨y, Nat.pos_of_ne_zero hy⟩

def Iso.support (e : G.Iso G) := univ.filter fun x => e.f x ≠ x

@[simp] theorem Iso.mem (e : G.Iso G) (x) : x ∈ e.support ↔ e.f x ≠ x := by simp [support]

structure Swap (G : Net n) extends G.Iso G where
  moves : ∃ x, f x ≠ x
  twice : ∀ x, f (f x) = x
  minimal : ∀ e : G.Iso G, (∃ x, e.f x ≠ x) → (∀ x, f x = x → e.f x = x) →
    ∀ x, e.f x = x → f x = x

theorem Iso.entry (e : G.Iso G) (h : ∃ x, e.f x ≠ x) :
    ∃ x y, e.f x = x ∧ e.f y ≠ y ∧ 0 < G.w x y := by
  obtain ⟨y, hy, hm⟩ := exists_min_image e.support G.height (by simpa [Finset.Nonempty] using h)
  obtain ⟨x, hx⟩ := e.parent ((e.mem _).mp hy)
  exact ⟨x, y, by_contra fun he => (G.climbs hx).not_ge (hm x ((e.mem _).mpr he)),
    (e.mem _).mp hy, hx⟩

theorem Iso.exit (e : G.Iso G) (h : ∃ x, e.f x ≠ x) :
    ∃ x y, e.f x ≠ x ∧ e.f y = y ∧ 0 < G.w x y := by
  obtain ⟨x, hx, hm⟩ := exists_max_image e.support G.height (by simpa [Finset.Nonempty] using h)
  obtain ⟨y, hy⟩ := e.child ((e.mem _).mp hx)
  exact ⟨x, y, (e.mem _).mp hx,
    by_contra fun he => (G.climbs hy).not_ge (hm y ((e.mem _).mpr he)), hy⟩

theorem swap_exists (h : G.Symmetric) : Nonempty (Swap G) := by
  have : Fintype (G.Iso G) := Fintype.ofFinite _
  let S := univ.filter (fun e : G.Iso G => ∃ x, e.f x ≠ x)
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty, Symmetric] using h
  obtain ⟨e, he, hm⟩ := exists_min_image S (fun e => e.support.card) hs
  have hmoves := (mem_filter.mp he).2
  have minmov (d : G.Iso G) (hd : ∃ x, d.f x ≠ x) (hl : ∀ x, e.f x = x → d.f x = x)
      (x : G.V) (hx : d.f x = x) : e.f x = x := by
    by_contra hne
    apply (hm d (mem_filter.mpr ⟨mem_univ _, hd⟩)).not_gt
    apply card_lt_card
    exact ⟨fun i hi => (e.mem _).mpr fun h => (d.mem _).mp hi (hl i h),
      fun hd' => (d.mem _).mp (hd' ((e.mem _).mpr hne)) hx⟩
  refine ⟨e, hmoves, ?_, minmov⟩
  intro z
  by_contra hz
  obtain ⟨x, y, hx, hy, hxy⟩ := e.entry hmoves
  apply hy
  apply minmov (e.trans e) ⟨z, hz⟩ (by intro a ha; change e.f (e.f a) = a; rw [ha, ha])
  change e.f (e.f y) = y
  have h₁ := e.arc x y
  rw [hx] at h₁
  have h₂ := e.arc x (e.f y)
  rw [hx] at h₂
  have hv := (pair_shape (G.row_le x) hxy (show 0 < G.w x (e.f y) by omega) hy.symm).2
    (e.f (e.f y))
  by_contra hn
  rw [point_ne (Ne.symm hn), point_ne (Ne.symm (e.f.injective.ne hy))] at hv
  omega

namespace Swap

variable (s : Swap G)

/-- Minimal support cannot be separated into nonempty unions of orbits without arcs
between the parts. -/
theorem connected (P : G.V → Prop) (inv : ∀ x, P (s.f x) ↔ P x)
    (arc : ∀ x y, s.f x ≠ x → s.f y ≠ y → 0 < G.w x y → (P x ↔ P y))
    (hit : ∃ x, s.f x ≠ x ∧ P x) : ∀ x, s.f x ≠ x → P x := by
  let g (x : G.V) := if P x then s.f x else x
  have ginv (x) : g (g x) = x := by by_cases hp : P x <;> simp [g, inv, hp, s.twice]
  have garc (x y) : G.w (g x) (g y) = G.w x y := by
    by_cases hx : s.f x = x
    · by_cases hy : P y
      · simpa [g, hx, hy] using s.arc x y
      simp [g, hx, hy]
    by_cases hy : s.f y = y
    · by_cases px : P x
      · simpa [g, hy, px] using s.arc x y
      simp [g, hy, px]
    have hx' : s.f (s.f x) ≠ s.f x := s.f.injective.ne hx
    have hy' : s.f (s.f y) ≠ s.f y := s.f.injective.ne hy
    by_cases px : P x <;> by_cases py : P y
    · simpa [g, px, py] using s.arc x y
    · simp only [g, px, py, ↓reduceIte]
      exact (Nat.eq_zero_of_not_pos fun h => py ((arc _ _ hx' hy h).mp ((inv x).mpr px))).trans
        (Nat.eq_zero_of_not_pos fun h => py ((arc _ _ hx hy h).mp px)).symm
    · simp only [g, px, py, ↓reduceIte]
      exact (Nat.eq_zero_of_not_pos fun h => px ((arc _ _ hx hy' h).mpr ((inv y).mpr py))).trans
        (Nat.eq_zero_of_not_pos fun h => px ((arc _ _ hx hy h).mpr py)).symm
    · simp [g, px, py]
  let e : G.Iso G := ⟨⟨g, g, ginv, ginv⟩,
    fun x => by change G.K (g x) = _; unfold g; split <;> simp [s.kind], garc⟩
  obtain ⟨z, hz, pz⟩ := hit
  intro x hx
  by_contra hp
  apply hx
  apply s.minimal e ⟨z, by change g z ≠ _; simpa [g, pz] using hz⟩
  · intro a ha
    change g a = _
    simp [g, ha]
  change g x = _
  simp [g, hp]

end Swap

end Net

end
end FixedLeafSymmetry
