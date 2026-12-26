module

public import AffineSP.Defs

public section

open scoped BigOperators

namespace AffineSP

private theorem canonical_mono {d : ℕ} (r : Coord d) (i j : Fin d) (hij : r i < r j) :
    canonical r i < canonical r j := by
  unfold canonical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hin, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hin, hlt.trans hij⟩
  · intro he
    have hj : r i ∈ (Finset.univ.image r).filter (fun x => x < r j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hij⟩
    have hi := Finset.mem_filter.mp (he.symm ▸ hj)
    exact (Nat.lt_irrefl _ hi.2).elim

private theorem canonical_lt {d : ℕ} (r : Coord d) (i j : Fin d) :
    canonical r i < canonical r j ↔ r i < r j := by
  constructor
  · intro hc
    rcases lt_trichotomy (r i) (r j) with h | h | h
    · exact h
    · have he : canonical r i = canonical r j := by simp [canonical, h]
      omega
    · have ht := canonical_mono r j i h
      omega
  · exact canonical_mono r i j

private theorem canonical_order {d : ℕ} (r s : Coord d)
    (h : ∀ i j, r i < r j ↔ s i < s j) : canonical r = canonical s := by
  classical
  have heq (i j : Fin d) : r i = r j ↔ s i = s j := by
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt]
    constructor
    · rintro ⟨hle, hnot⟩
      exact ⟨le_of_not_gt (fun ht => (not_lt_of_ge hle) ((h j i).mpr ht)),
        fun ht => hnot ((h i j).mpr ht)⟩
    · rintro ⟨hle, hnot⟩
      exact ⟨le_of_not_gt (fun ht => (not_lt_of_ge hle) ((h j i).mp ht)),
        fun ht => hnot ((h i j).mp ht)⟩
  funext i
  unfold canonical
  let a := (Finset.univ.image r).filter (fun x => x < r i)
  let b := (Finset.univ.image s).filter (fun x => x < s i)
  have pre (x : ℕ) (hx : x ∈ a) : ∃ j : Fin d, r j = x := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    exact ⟨j, hj⟩
  let send (x : ℕ) (hx : x ∈ a) := s (Classical.choose (pre x hx))
  apply Finset.card_bij send
  · intro x hx
    have hp := Classical.choose_spec (pre x hx)
    have hlt : r (Classical.choose (pre x hx)) < r i := by
      rw [hp]
      exact (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, (h _ _).mp hlt⟩
  · intro x hx y hy he
    have ht := (heq _ _).mpr he
    rw [Classical.choose_spec (pre x hx), Classical.choose_spec (pre y hy)] at ht
    exact ht
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    have hj : r j ∈ a :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
        (h j i).mpr (Finset.mem_filter.mp hy).2⟩
    exact ⟨r j, hj, (heq _ _).mp (Classical.choose_spec (pre (r j) hj))⟩

private theorem lastAt_bound {d : ℕ} (masks : List (Col d)) (i : Fin d) :
    lastAt masks i ≤ masks.length := by
  induction masks with
  | nil => simp [lastAt]
  | cons m rest ih =>
    simp only [lastAt, List.length_cons]
    split
    · omega
    · split <;> omega

private theorem lastAt_append {d : ℕ} (masks : List (Col d)) (mask : Col d) (i : Fin d) :
    lastAt (masks ++ [mask]) i = if i ∈ mask then masks.length + 1 else lastAt masks i := by
  induction masks with
  | nil =>
    by_cases h : i ∈ mask <;> simp [lastAt, h]
  | cons head rest ih =>
    by_cases h : i ∈ mask
    · simp [lastAt, ih, h]
    · simp [lastAt, ih, h]

theorem append_shape_eq {d : ℕ} (masks : List (Col d)) (mask : Col d) :
    shape (masks ++ [mask]) = appendShape (shape masks) mask := by
  unfold shape appendShape
  apply canonical_order
  intro i j
  rw [lastAt_append, lastAt_append]
  have hmax (a : Fin d) :
      canonical (lastAt masks) a ≤ Finset.univ.sup (canonical (lastAt masks)) :=
    Finset.le_sup (Finset.mem_univ a)
  by_cases hi : i ∈ mask <;> by_cases hj : j ∈ mask <;>
    simp only [hi, hj, ite_true, ite_false]
  · simp
  · have hb := lastAt_bound masks j
    have hc := hmax j
    omega
  · have hb := lastAt_bound masks i
    have hc := hmax i
    omega
  · exact (canonical_lt (lastAt masks) i j).symm

theorem canonical_orientation {d : ℕ} (r : Coord d) (i j : Fin d) :
    orientation (canonical r i) (canonical r j) = orientation (r i) (r j) := by
  simp only [orientation, canonical_lt]

theorem step_orientation {d : ℕ} (r : Coord d) (mask : Col d) (i j : Fin d) :
    orientation (appendShape r mask i) (appendShape r mask j) =
      if i ∈ mask then (if j ∈ mask then .neutral else .left)
      else (if j ∈ mask then .right else orientation (r i) (r j)) := by
  unfold appendShape
  rw [canonical_orientation]
  have hr (a : Fin d) : r a < Finset.univ.sup r + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
  by_cases hi : i ∈ mask <;> by_cases hj : j ∈ mask <;>
    simp [hi, hj, orientation, hr, not_lt_of_ge (Nat.le_of_lt (hr i))]

end AffineSP
