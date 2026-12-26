import DivergingKmers.Boundary
import DivergingKmers.PairLaw

/-! Exact boundary-collision probabilities under the actual finite iid pair law.
The full word marginals are proved uniform by summing the other word; no boundary
probability or reconstruction conclusion is assumed.
-/

noncomputable section
open scoped BigOperators
namespace DivergingKmers

private theorem site_left_sum (ρ : ℝ) (b : Bool) :
    (∑ c : Bool, siteWeight ρ (b, c)) = 1 / 2 := by
  cases b <;> simp [Fintype.sum_bool, siteWeight, sign] <;> ring

private theorem site_right_sum (ρ : ℝ) (c : Bool) :
    (∑ b : Bool, siteWeight ρ (b, c)) = 1 / 2 := by
  cases c <;> simp [Fintype.sum_bool, siteWeight, sign] <;> ring

private def splitPairWords (n : ℕ) :
    (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun xy := fun i => (xy.1 i, xy.2 i)
  left_inv z := by funext i; exact Prod.eta (z i)
  right_inv xy := by cases xy; rfl

theorem pairIID_left_event (n : ℕ) (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (E : (Fin n → Bool) → Prop) :
    eventMass (pairIID ρ hρ0 hρ1)
      (fun z : Fin n → Bool × Bool => E (fun i => (z i).1)) =
      eventMass (uniformWordLaw n) E := by
  classical
  change (∑ z : Fin n → Bool × Bool,
      if E (fun i => (z i).1) then iidWeight ρ z else 0) =
    ∑ x : Fin n → Bool, if E x then 1 / (2 : ℝ)^n else 0
  calc
    _ = ∑ xy : (Fin n → Bool) × (Fin n → Bool),
        if E xy.1 then ∏ i, siteWeight ρ (xy.1 i, xy.2 i) else 0 := by
      rw [← (splitPairWords n).sum_comp (fun xy =>
        if E xy.1 then ∏ i, siteWeight ρ (xy.1 i, xy.2 i) else 0)]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : E (fun i => (z i).1) <;>
        simp [splitPairWords, iidWeight, hz]
    _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        if E x then ∏ i, siteWeight ρ (x i, y i) else 0 :=
      Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : E x
      · simp only [if_pos hx]
        rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => siteWeight ρ (x i, b))]
        simp_rw [site_left_sum]
        simp [one_div_pow]
      · simp [hx]

theorem pairIID_right_event (n : ℕ) (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (E : (Fin n → Bool) → Prop) :
    eventMass (pairIID ρ hρ0 hρ1)
      (fun z : Fin n → Bool × Bool => E (fun i => (z i).2)) =
      eventMass (uniformWordLaw n) E := by
  classical
  change (∑ z : Fin n → Bool × Bool,
      if E (fun i => (z i).2) then iidWeight ρ z else 0) =
    ∑ y : Fin n → Bool, if E y then 1 / (2 : ℝ)^n else 0
  calc
    _ = ∑ xy : (Fin n → Bool) × (Fin n → Bool),
        if E xy.2 then ∏ i, siteWeight ρ (xy.1 i, xy.2 i) else 0 := by
      rw [← (splitPairWords n).sum_comp (fun xy =>
        if E xy.2 then ∏ i, siteWeight ρ (xy.1 i, xy.2 i) else 0)]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : E (fun i => (z i).2) <;>
        simp [splitPairWords, iidWeight, hz]
    _ = ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
        if E y then ∏ i, siteWeight ρ (x i, y i) else 0 :=
      Fintype.sum_prod_type_right _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : E y
      · simp only [if_pos hy]
        rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => siteWeight ρ (b, y i))]
        simp_rw [site_right_sum]
        simp [one_div_pow]
      · simp [hy]

theorem pair_left_boundary_mass {a h : ℕ} (ha : 0 < a)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    eventMass (pairIID ρ hρ0 hρ1)
      (fun z : Fin (a + h) → Bool × Bool =>
        PeriodicWord a h (fun i => (z i).1)) = 1 / (2 : ℝ)^h := by
  rw [pairIID_left_event]
  exact uniform_periodic_mass ha

theorem pair_right_boundary_mass {a h : ℕ} (ha : 0 < a)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    eventMass (pairIID ρ hρ0 hρ1)
      (fun z : Fin (a + h) → Bool × Bool =>
        PeriodicWord a h (fun i => (z i).2)) = 1 / (2 : ℝ)^h := by
  rw [pairIID_right_event]
  exact uniform_periodic_mass ha

theorem pair_boundary_collision_bound {a h : ℕ} (ha : 0 < a)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    eventMass (pairIID ρ hρ0 hρ1)
      (fun z : Fin (a + h) → Bool × Bool =>
        PeriodicWord a h (fun i => (z i).1) ∨
        PeriodicWord a h (fun i => (z i).2)) ≤ 2 / (2 : ℝ)^h := by
  have hu := event_union (pairIID ρ hρ0 hρ1)
    (fun z : Fin (a + h) → Bool × Bool => PeriodicWord a h (fun i => (z i).1))
    (fun z : Fin (a + h) → Bool × Bool => PeriodicWord a h (fun i => (z i).2))
  rw [pair_left_boundary_mass ha, pair_right_boundary_mass ha] at hu
  calc
    _ ≤ 1 / (2 : ℝ)^h + 1 / (2 : ℝ)^h := hu
    _ = _ := by ring

end DivergingKmers
