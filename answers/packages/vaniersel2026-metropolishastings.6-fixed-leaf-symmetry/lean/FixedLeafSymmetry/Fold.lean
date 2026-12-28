module

public import FixedLeafSymmetry.Boundary

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

namespace Swap

variable (s : Swap G) {x y z : G.V}

def fixedSum (w : G.V → ℕ) : ℕ := ∑ x, if s.Fix x then w x else 0

theorem fixed_only {w : G.V → ℕ} (h : ∀ x, 0 < w x → s.Fix x) :
    s.fixedSum w = ∑ x, w x := by
  apply sum_congr rfl
  intro x _
  split
  · rfl
  exact (Nat.eq_zero_of_not_pos (fun hx => ‹¬s.Fix x› (h x hx))).symm

theorem fixed_none {w : G.V → ℕ} (h : ∀ x, s.Fix x → w x = 0) : s.fixedSum w = 0 := by
  apply sum_eq_zero
  intro x _
  split
  · exact h x ‹_›
  rfl

theorem fixed_fork (hx : s.Fix x) (hy : ¬s.Fix y) (h : 0 < G.w x y) :
    s.fixedSum (G.w x) = G.w y x ∧ s.fixedSum (fun i => G.w i x) = G.w x y := by
  obtain ⟨hk, hw⟩ := s.fork hx hy h
  have h₀ : G.w y x = 0 := Nat.eq_zero_of_not_pos fun hp => (G.climbs h).not_ge (G.climbs hp).le
  rw [h₀, hw y, point_self, point_ne (show s.f y ≠ y from hy)]
  constructor
  · apply s.fixed_none
    intro i hi
    rw [hw, point_ne (show y ≠ i by rintro rfl; contradiction),
      point_ne (show s.f y ≠ i by rintro rfl; exact hy ((s.fix_f y).mp hi))]
  rw [s.fixed_only, G.col, hk]
  · rfl
  intro z hz
  by_contra hz'
  exact (show Kind.tree ≠ (Kind.ret : Kind n) by simp) (hk.symm.trans (s.seam hx hz' hz).1)

theorem fixed_seam (hx : s.Fix x) (hy : ¬s.Fix y) (h : 0 < G.w y x) :
    s.fixedSum (G.w x) = G.w y x ∧ s.fixedSum (fun i => G.w i x) = G.w x y := by
  obtain ⟨hk, hw⟩ := s.seam hx hy h
  have h₀ : G.w x y = 0 := Nat.eq_zero_of_not_pos fun hp => (G.climbs h).not_ge (G.climbs hp).le
  rw [h₀, hw y, point_self, point_ne (show s.f y ≠ y from hy)]
  constructor
  · rw [s.fixed_only, G.row, hk]
    · rfl
    intro z hz
    by_contra hz'
    exact (show Kind.ret ≠ (Kind.tree : Kind n) by simp) (hk.symm.trans (s.fork hx hz' hz).1)
  apply s.fixed_none
  intro i hi
  rw [hw, point_ne (show y ≠ i by rintro rfl; contradiction),
    point_ne (show s.f y ≠ i by rintro rfl; exact hy ((s.fix_f y).mp hi))]

theorem boundary_degree (hx : s.Fix x) {u : s.Base} (hu : ¬s.Fix u.val) :
    (if s.π x = u then s.fixedSum (G.w x) else 0) = G.w u.val x ∧
    (if s.π x = u then s.fixedSum (fun i => G.w i x) else 0) = G.w x u.val := by
  by_cases he : s.π x = u
  · rw [ite_eq_left he, ite_eq_left he]
    rcases (s.π_hit hu hx).mp he with h|h
    · exact s.fixed_fork hx hu h
    · exact s.fixed_seam hx hu h
  rw [ite_eq_right he, ite_eq_right he]
  have hn := mt (s.π_hit hu hx).mpr he
  unfold joins at hn
  omega

def still (u v : s.Base) : ℕ := ∑ x, ∑ y,
  if s.Fix x ∧ s.Fix y ∧ s.π x = u ∧ s.π y = v then G.w x y else 0

theorem base_fixed {u : s.Base} (hu : s.Fix u.val) : ¬s.Rim u.val :=
  ((s.fix_center u.val).mp (by rwa [u.property])).2

theorem fixed_clean {u : s.Base} (hu : s.Fix u.val) :
    s.fixedSum (G.w u.val) = (G.K u.val).out ∧
    s.fixedSum (fun i => G.w i u.val) = (G.K u.val).inn := by
  rw [← G.row, ← G.col]
  constructor
  · exact s.fixed_only fun i hi => by_contra fun hn => s.base_fixed hu ⟨hu, i, hn, .inl hi⟩
  exact s.fixed_only fun i hi => by_contra fun hn => s.base_fixed hu ⟨hu, i, hn, .inr hi⟩

theorem still_row (u : s.Base) :
    ∑ v, s.still u v = s.fixedSum (G.w u.val) := by
  have eq : ∑ v, s.still u v =
      ∑ x, if s.Fix x then (if s.π x = u then s.fixedSum (G.w x) else 0) else 0 := by
    unfold still
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    by_cases hx : s.Fix x <;> by_cases he : s.π x = u <;>
      simp [hx, he, fixedSum, ite_and]
  rw [eq]
  by_cases hu : s.Fix u.val
  · rw [sum_eq_single u.val]
    · simp [hu]
    · intro x _ hn
      simp [show s.π x ≠ u from fun h => hn (s.π_fixed hu h)]
    simp
  apply sum_congr rfl
  intro x _
  by_cases hx : s.Fix x
  · simpa [hx] using (s.boundary_degree hx hu).1
  simp [hx]

theorem still_col (u : s.Base) :
    ∑ v, s.still v u = s.fixedSum (fun i => G.w i u.val) := by
  have eq : ∑ v, s.still v u =
      ∑ y, if s.Fix y then (if s.π y = u then s.fixedSum (fun i => G.w i y) else 0) else 0 := by
    unfold still
    simp_rw [sum_comm (f := fun (x y : G.V) =>
      if s.Fix x ∧ s.Fix y ∧ s.π x = _ ∧ s.π y = u then G.w x y else 0)]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    by_cases hy : s.Fix y <;> by_cases he : s.π y = u <;>
      simp [hy, he, fixedSum, ite_and]
  rw [eq]
  by_cases hu : s.Fix u.val
  · rw [sum_eq_single u.val]
    · simp [hu]
    · intro x _ hn
      simp [show s.π x ≠ u from fun h => hn (s.π_fixed hu h)]
    simp
  apply sum_congr rfl
  intro x _
  by_cases hx : s.Fix x
  · simpa [hx] using (s.boundary_degree hx hu).2
  simp [hx]

theorem orbit_sum (w : G.V → ℕ) :
    s.fixedSum w + (∑ v : s.Base, if ¬s.Fix v.val then w v.val + w (s.f v.val) else 0)
      = ∑ i, w i := by
  have split (v : s.Base) : (if ¬s.Fix v.val then w v.val + w (s.f v.val) else 0) =
      ∑ i, if ¬s.Fix i ∧ s.π i = v then w i else 0 := by
    by_cases hv : s.Fix v.val
    · simp only [hv, not_true_eq_false, ↓reduceIte]
      symm
      apply sum_eq_zero
      intro i _
      split
      · rename_i h
        exact (h.1 (by rw [s.π_fixed hv h.2]; exact hv)).elim
      rfl
    rw [ite_eq_left hv, ← sum_subset (s₁ := {v.val, s.f v.val}) (subset_univ _)]
    · simp [show v.val ≠ s.f v.val from Ne.symm hv, hv]
    intro i _ hi
    split
    · rename_i h
      exact (hi (by simpa using s.π_pair h.1 h.2)).elim
    rfl
  simp_rw [split]
  rw [sum_comm, fixedSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : s.Fix i <;> simp [hi]

def orbit (u v : s.Base) : ℕ :=
  if ¬s.Fix u.val ∧ ¬s.Fix v.val then G.w u.val v.val + G.w u.val (s.f v.val) else 0

def quotient (u v : s.Base) : ℕ := s.still u v + s.orbit u v

theorem row (u : s.Base) : ∑ v, s.quotient u v = (G.K u.val).out := by
  simp only [quotient, sum_add_distrib, s.still_row]
  by_cases hu : s.Fix u.val
  · simp [orbit, hu, (s.fixed_clean hu).1]
  simp only [orbit, hu, not_false_eq_true, true_and]
  exact (s.orbit_sum _).trans (G.row u.val)

theorem col (u : s.Base) : ∑ v, s.quotient v u = (G.K u.val).inn := by
  simp only [quotient, sum_add_distrib, s.still_col]
  by_cases hu : s.Fix u.val
  · simp [orbit, hu, (s.fixed_clean hu).2]
  have hf (x : G.V) : G.w x (s.f u.val) = G.w (s.f x) u.val := by
    simpa [s.twice] using s.arc (s.f x) u.val
  simp only [orbit, hu, not_false_eq_true, and_true, hf]
  exact (s.orbit_sum _).trans (G.col u.val)

theorem still_iff (u v : s.Base) : 0 < s.still u v ↔
    ∃ x y, s.Fix x ∧ s.Fix y ∧ s.π x = u ∧ s.π y = v ∧ 0 < G.w x y := by
  unfold still
  have hiff (P : Prop) [Decidable P] (a : ℕ) : ¬(if P then a else 0) = 0 ↔ P ∧ ¬a = 0 := by
    by_cases hp : P <;> simp [hp]
  simp only [Nat.pos_iff_ne_zero, ne_eq, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_univ, true_implies, not_forall, hiff, and_assoc]

def ht (x : G.V) := G.height x + G.height (s.f x)

@[simp] theorem ht_f (x) : s.ht (s.f x) = s.ht x := by simp [ht, s.twice, add_comm]

theorem increases (h : 0 < G.w x y) : s.ht x < s.ht y := by
  have h' := G.climbs (show 0 < G.w (s.f x) (s.f y) by rwa [s.arc])
  exact Nat.add_lt_add (G.climbs h) h'

theorem ht_moved (hx : ¬s.Fix x) : s.ht (s.π x).val = s.ht x := by
  rcases s.π_moved hx with e|e <;> simp [e]

theorem climb_fixed (hx : s.Fix x) (hy : s.Fix y) (h : 0 < G.w x y) :
    s.ht (s.π x).val < s.ht (s.π y).val := by
  have hlo : s.ht (s.π x).val ≤ s.ht x := by
    by_cases hr : s.Rim x
    · obtain ⟨z, hz, hjoin⟩ := hr.2
      rw [s.π_rim hx hz hjoin, s.ht_moved hz]
      rcases hjoin with g|g
      · have eq := (s.fixed_fork hx hz g).1
        have le : G.w x y ≤ s.fixedSum (G.w x) := by
          simpa [hy, fixedSum] using single_le_sum (f := fun i => if s.Fix i then G.w x i else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ y)
        exact ((G.climbs g).not_ge (G.climbs (h.trans_le (le.trans_eq eq))).le).elim
      exact (s.increases g).le
    exact le_of_eq (congrArg s.ht (s.center_fixed hx hr))
  have hhi : s.ht y ≤ s.ht (s.π y).val := by
    by_cases hr : s.Rim y
    · obtain ⟨z, hz, hjoin⟩ := hr.2
      rw [s.π_rim hy hz hjoin, s.ht_moved hz]
      rcases hjoin with g|g
      · exact (s.increases g).le
      have eq := (s.fixed_seam hy hz g).2
      have le : G.w x y ≤ s.fixedSum (fun i => G.w i y) := by
        simpa [hx, fixedSum] using single_le_sum (f := fun i => if s.Fix i then G.w i y else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ x)
      exact ((G.climbs g).not_ge (G.climbs (h.trans_le (le.trans_eq eq))).le).elim
    exact le_of_eq (congrArg s.ht (s.center_fixed hy hr)).symm
  exact hlo.trans_lt ((s.increases h).trans_le hhi)

theorem acyclic (u v : s.Base) (h : 0 < s.quotient u v) : s.ht u.val < s.ht v.val := by
  by_cases hs : 0 < s.still u v
  · obtain ⟨x, y, hx, hy, rfl, rfl, hxy⟩ := (s.still_iff u v).mp hs
    exact s.climb_fixed hx hy hxy
  have ho : 0 < s.orbit u v := by unfold quotient at h; omega
  unfold orbit at ho
  split at ho
  · by_cases hp : 0 < G.w u.val v.val
    · exact s.increases hp
    simpa using s.increases (show 0 < G.w u.val (s.f v.val) by omega)
  contradiction

theorem external {k : Kind n} (h : ∃! x, G.K x = k) (ht : k ≠ .tree) (hr : k ≠ .ret) :
    ∃! u : s.Base, G.K u.val = k := by
  obtain ⟨x, hx, hu⟩ := h
  have hf : s.Fix x := hu _ ((s.kind x).trans hx)
  have hn : ¬ s.Rim x := fun hp => (s.rim_kind hp).elim
    (fun e => ht (hx.symm.trans e)) (fun e => hr (hx.symm.trans e))
  exact ⟨⟨x, s.center_fixed hf hn⟩, hx, fun _ h => Subtype.ext (hu _ h)⟩

/-- Fold the moved orbits and absorb the unary boundary vertices. -/
def fold : Net n where
  V := s.Base
  K u := G.K u.val
  w := s.quotient
  row := s.row
  col := s.col
  stem := s.external G.stem (by simp) (by simp)
  leaves i := s.external (G.leaves i) (by simp) (by simp)
  acyclic := ⟨fun u => s.ht u.val, s.acyclic⟩

end Swap

end Net

end
end FixedLeafSymmetry
