module

public import FixedLeafSymmetry.Fold

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

/-- A connected region and the map from the expanded network to its carrier.
Outside the region the vertices and their mutual arcs are unchanged. -/
structure Pattern (P G : Net n) where
  site : Finset P.V
  nonempty : site.Nonempty
  connected : ∀ U : Finset P.V, U ⊆ site → U.Nonempty → U ≠ site →
    ∃ u ∈ U, ∃ v ∈ site, v ∉ U ∧ Swap.joins u v
  proj : G.V → P.V
  onto : Function.Surjective proj
  narrow (u : P.V) : #{x | proj x = u} ≤ 6
  unique : ∀ x y, proj x ∉ site → proj x = proj y → x = y
  internal : ∀ x, proj x ∈ site → G.K x = .tree ∨ G.K x = .ret
  external : ∀ x, proj x ∉ site → G.K x = P.K (proj x)
  preserved : ∀ x y, proj x ∉ site → proj y ∉ site → G.w x y = P.w (proj x) (proj y)
  localize : ∀ x y, 0 < G.w x y → proj x = proj y ∨ 0 < P.w (proj x) (proj y)

namespace Swap

variable (s : Swap G) {x y z : G.V}

def region : Finset s.Base := univ.filter fun u => ¬s.Fix u.val

@[simp] theorem mem_region (u : s.Base) : u ∈ s.region ↔ ¬s.Fix u.val := by simp [region]

theorem region_nonempty : s.region.Nonempty := by
  obtain ⟨x, hx⟩ := s.moves
  exact ⟨s.π x, (s.mem_region _).mpr (s.π_moved' hx)⟩

theorem size : s.fold.rank + 2 ≤ G.rank ∧
    s.region.card ≤ 2 * (G.rank - s.fold.rank) := by
  let keep := (univ : Finset s.Base).image Subtype.val
  let mate := s.region.image (fun u => s.f u.val)
  have hk : keep.card = Fintype.card s.fold.V :=
    (card_image_of_injective _ Subtype.val_injective).trans card_univ
  have hm : mate.card = s.region.card :=
    card_image_of_injective _ (s.f.injective.comp Subtype.val_injective)
  have dis : Disjoint keep mate := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, he⟩ := mem_image.mp hy
    have ev : v = u := by
      have ee := congrArg s.π he
      rw [s.π_f, s.π_val] at ee
      exact ee.trans (s.π_val u)
    subst v
    exact (s.mem_region u).mp hv he
  have miss (x : G.V) (hr : s.Rim x) : x ∉ keep ∪ mate := by
    intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨u, _, rfl⟩ := mem_image.mp h
      exact s.base_fixed hr.1 hr
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact (s.mem_region u).mp hu ((s.fix_f u.val).mp hr.1)
  obtain ⟨a, b, ha, hb, hab⟩ := s.toIso.entry s.moves
  obtain ⟨c, d, hc, hd, hcd⟩ := s.toIso.exit s.moves
  have hn : a ≠ d := fun h => by
    have e := (s.fork ha hb hab).1
    rw [h, (s.seam hd hc hcd).1] at e
    contradiction
  have h₁ := miss a ⟨ha, b, hb, .inl hab⟩
  have h₂ := miss d ⟨hd, c, hc, .inr hcd⟩
  have h := card_le_univ (insert a (insert d (keep ∪ mate)))
  rw [card_insert_of_notMem (by simp [hn, h₁]), card_insert_of_notMem h₂,
    card_union_of_disjoint dis, hk, hm, s.fold.sizes.1, G.sizes.1] at h
  have hpos := card_pos.mpr s.region_nonempty
  omega

theorem moved_arc (hx : ¬ s.Fix x) (hy : ¬s.Fix y) (h : 0 < G.w x y) :
    0 < s.quotient (s.π x) (s.π y) := by
  apply lt_of_lt_of_le _ (Nat.le_add_left _ _)
  rw [orbit, ite_eq_left ⟨s.π_moved' hx, s.π_moved' hy⟩]
  rcases s.π_moved hx with e|e <;> rcases s.π_moved hy with d|d <;>
    rw [e, d] <;> try simp only [s.twice, s.arc]
  all_goals omega

theorem moved_joins (hx : ¬s.Fix x) (hy : ¬s.Fix y) (h : joins x y) :
    joins (G := s.fold) (s.π x) (s.π y) :=
  h.imp (s.moved_arc hx hy) (s.moved_arc hy hx)

theorem cross (U : Finset s.Base) (hU : U ⊆ s.region) (h₁ : U.Nonempty)
    (h₂ : U ≠ s.region) : ∃ u ∈ U, ∃ v ∈ s.region, v ∉ U ∧ joins (G := s.fold) u v := by
  by_contra! hn
  have closed (x y : G.V) (hx : ¬s.Fix x) (hy : ¬s.Fix y) (hj : joins x y)
      (hu : s.π x ∈ U) : s.π y ∈ U := by
    by_contra he
    exact hn _ hu _ ((s.mem_region _).mpr (s.π_moved' hy)) he (s.moved_joins hx hy hj)
  obtain ⟨u, hu⟩ := h₁
  have allin := s.connected (fun x => s.π x ∈ U) (by simp)
    (fun x y hx hy h => ⟨closed x y hx hy (.inl h), closed y x hy hx (.inr h)⟩)
    ⟨u.val, (s.mem_region _).mp (hU hu), by simpa⟩
  apply h₂
  exact Subset.antisymm hU fun v hv => by simpa using allin v.val ((s.mem_region _).mp hv)

theorem neighbor_count (G : Net n) (x : G.V) : #{y | joins x y} ≤ 4 := by
  have h : ∑ y, (if joins x y then (1 : ℕ) else 0) ≤ ∑ y, (G.w x y + G.w y x) := by
    apply sum_le_sum
    intro y _
    split
    · rename_i h
      unfold joins at h
      omega
    omega
  simp only [sum_boole, sum_add_distrib] at h
  exact le_trans h (Nat.add_le_add (G.row_le x) (G.col_le x))

theorem narrow (u : s.Base) : #{x | s.π x = u} ≤ 6 := by
  have inc : (univ.filter fun x => s.π x = u) ⊆ insert u.val (insert (s.f u.val)
      (univ.filter fun x => joins u.val x)) := by
    intro x hx
    have he := (mem_filter.mp hx).2
    by_cases hu : s.Fix u.val
    · simp [s.π_fixed hu he]
    by_cases hf : s.Fix x
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.mpr ⟨mem_univ _, joins_symm ((s.π_hit hu hf).mp he)⟩))
    rcases s.π_pair hf he with e|e <;> simp [e]
  exact (card_le_card inc).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right
      (neighbor_count G u.val) 1)) 1))

theorem preserve {u v : s.Base} (hu : s.Fix u.val) (hv : s.Fix v.val) :
    s.quotient u v = G.w u.val v.val := by
  simp only [quotient, orbit, hu, not_true_eq_false, false_and, ↓reduceIte, add_zero]
  unfold still
  rw [sum_eq_single u.val]
  · rw [sum_eq_single v.val]
    · simp [hu, hv]
    · intro y _ hn
      simp [show s.π y ≠ v from fun h => hn (s.π_fixed hv h)]
    simp
  · intro x _ hn
    simp [show s.π x ≠ u from fun h => hn (s.π_fixed hu h)]
  simp

theorem localize (x y : G.V) (h : 0 < G.w x y) :
    s.π x = s.π y ∨ 0 < s.quotient (s.π x) (s.π y) := by
  by_cases hx : s.Fix x <;> by_cases hy : s.Fix y
  · right
    apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
    exact (s.still_iff _ _).mpr ⟨x, y, hx, hy, rfl, rfl, h⟩
  · exact .inl (s.π_rim hx hy (.inl h))
  · exact .inl (s.π_rim hy hx (.inr h)).symm
  exact .inr (s.moved_arc hx hy h)

def pattern : Pattern s.fold G where
  site := s.region
  nonempty := s.region_nonempty
  connected := s.cross
  proj := s.π
  onto := fun u => ⟨u.val, s.π_val u⟩
  narrow := s.narrow
  unique x y hx h := by
    have hf : s.Fix (s.π x).val := by_contra fun h => hx ((s.mem_region _).mpr h)
    exact (s.π_fixed hf rfl).trans (s.π_fixed hf h.symm).symm
  internal x hx := by
    have hv := (s.mem_region _).mp hx
    by_cases hf : s.Fix x
    · exact s.rim_kind (by_contra fun hn => hv ((s.fix_center x).mpr ⟨hf, hn⟩))
    cases hk : G.K x with
    | root => exact (hf (s.toIso.root_fixed hk)).elim
    | leaf i => exact (hf (s.toIso.leaf_fixed hk)).elim
    | tree => exact .inl rfl
    | ret => exact .inr rfl
  external x hx := congrArg G.K (s.π_fixed (u := s.π x) (by_contra fun h => hx ((s.mem_region _).mpr h)) rfl)
  preserved x y hx hy := by
    have hf : s.Fix (s.π x).val := by_contra fun h => hx ((s.mem_region _).mpr h)
    have hg : s.Fix (s.π y).val := by_contra fun h => hy ((s.mem_region _).mpr h)
    exact (congrArg₂ G.w (s.π_fixed hf rfl) (s.π_fixed hg rfl)).trans (s.preserve hf hg).symm
  localize := s.localize

end Swap

end Net

end
end FixedLeafSymmetry
