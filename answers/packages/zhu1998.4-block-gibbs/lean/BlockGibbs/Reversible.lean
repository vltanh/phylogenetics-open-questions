module

public import BlockGibbs.Core

@[expose] public section

noncomputable section

open scoped BigOperators

namespace BlockGibbs

variable {Ω : Type} [Fintype Ω]

theorem heat_bath_balance (w : Ω → ℝ) (related : Ω → Ω → Prop)
    [DecidableRel related] (equiv : Equivalence related) (x y : Ω) :
    w x * heatBath w related x y = w y * heatBath w related y x := by
  by_cases hxy : related x y
  · have hyx := equiv.symm hxy
    have hden : (∑ z, if related x z then w z else 0) =
        ∑ z, if related y z then w z else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      have hz : related x z ↔ related y z :=
        ⟨equiv.trans hyx, equiv.trans hxy⟩
      by_cases hxz : related x z
      · simp [hxz, hz.mp hxz]
      · have hyz : ¬ related y z := fun h => hxz (hz.mpr h)
        simp [hxz, hyz]
    simp only [heatBath, hxy, hyx, ite_true, hden]
    ring
  · have hyx : ¬related y x := fun h => hxy (equiv.symm h)
    simp [heatBath, hxy, hyx]

theorem heat_bath_row_sum (w : Ω → ℝ) (related : Ω → Ω → Prop) [DecidableRel related]
    (hweight : ∀ x, 0 < w x) (hrefl : ∀ x, related x x) (x : Ω) :
    ∑ y, heatBath w related x y = 1 := by
  let denom := ∑ z, if related x z then w z else 0
  have denom_pos : 0 < denom := by
    have h : w x ≤ denom := by
      have hsingle := Finset.single_le_sum
        (f := fun z => if related x z then w z else 0)
        (fun z _ => by split_ifs <;> simp [le_of_lt (hweight z)]) (Finset.mem_univ x)
      simpa only [hrefl x, ite_true] using hsingle
    exact (hweight x).trans_le h
  have h (y : Ω) : heatBath w related x y =
      (if related x y then w y else 0) / denom := by
    unfold heatBath denom
    by_cases hy : related x y <;> simp [hy]
  simp_rw [h, ← Finset.sum_div]
  exact div_self denom_pos.ne'

theorem scan_balance {U : Type} [Fintype U] (p : U → ℝ) (w : Ω → ℝ)
    (rel : U → Ω → Ω → Prop) [∀ u, DecidableRel (rel u)]
    (equiv : ∀ u, Equivalence (rel u)) (x y : Ω) :
    w x * scan p w rel x y = w y * scan p w rel y x := by
  simp only [scan, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = p u * (w x * heatBath w (rel u) x y) := by ring
    _ = p u * (w y * heatBath w (rel u) y x) := by rw [heat_bath_balance w (rel u) (equiv u)]
    _ = _ := by ring

theorem scan_stationarity {U : Type} [Fintype U] (p : U → ℝ) (w : Ω → ℝ)
    (rel : U → Ω → Ω → Prop) [∀ u, DecidableRel (rel u)]
    (weights : ∑ u, p u = 1) (support : ∀ x, 0 < w x)
    (equiv : ∀ u, Equivalence (rel u)) (y : Ω) :
    ∑ x, w x * scan p w rel x y = w y := by
  simp_rw [scan_balance p w rel equiv]
  rw [← Finset.mul_sum]
  simp only [scan]
  rw [Finset.sum_comm]
  have h (u : U) : (∑ x, heatBath w (rel u) y x) = 1 :=
    heat_bath_row_sum w (rel u) support (equiv u).refl y
  simp_rw [← Finset.mul_sum, h, mul_one]
  rw [weights, mul_one]

end BlockGibbs
