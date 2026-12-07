module
public import RowCrossover.Defs

public section

namespace RowCrossover

private theorem breed_row {R : Type} {J : R → Type} (m : ScalarMask R J)
    (hm : RowConstant m) (x y : RowTable R J) (r : R) (j : J r) :
    breed m x y r = cond (m r j) (y r) (x r) := by
  funext k
  have hk := hm r k j
  cases hj : m r j <;> simp [breed, hk, hj]

private theorem normalize_stochastic {R : Type} {J : R → Type}
    [∀ r, Fintype (J r)] (x : RowTable R J) (hx : RawValid x) :
    Stochastic (normalize x) := by
  refine ⟨fun r j => div_nonneg (hx.1 r j) (hx.2 r).le, fun r => ?_⟩
  simp only [rowMass, normalize, ← Finset.sum_div]
  exact div_self (ne_of_gt (hx.2 r))

private theorem stochastic_raw {R : Type} {J : R → Type}
    [∀ r, Fintype (J r)] (x : RowTable R J) (hx : Stochastic x) : RawValid x :=
  ⟨hx.1, fun r => by simp [hx.2 r]⟩

private theorem normalize_eq_self {R : Type} {J : R → Type}
    [∀ r, Fintype (J r)] (x : RowTable R J) (hx : Stochastic x) :
    normalize x = x := by
  funext r j
  simp [normalize, hx.2 r]

private theorem breed_raw_and_normalize {R : Type} {J : R → Type}
    [∀ r, Fintype (J r)] (hne : ∀ r, Nonempty (J r)) (m : ScalarMask R J)
    (hm : RowConstant m) (x y : RowTable R J) (hx : RawValid x) (hy : RawValid y) :
    RawValid (breed m x y) ∧ normalize (breed m x y) = breed m (normalize x) (normalize y) := by
  refine ⟨⟨fun r j => ?_, fun r => ?_⟩, ?_⟩
  · have h := congrFun (breed_row m hm x y r j) j
    cases he : m r j
    · simpa [h, he] using hx.1 r j
    · simpa [h, he] using hy.1 r j
  · have ⟨j⟩ := hne r
    have h := breed_row m hm x y r j
    cases he : m r j
    · simpa [rowMass, h, he] using hx.2 r
    · simpa [rowMass, h, he] using hy.2 r
  · funext r j
    have h := breed_row m hm x y r j
    simp only [normalize, rowMass]
    rw [h]
    cases he : m r j <;> simp [breed, normalize, rowMass, he]

private theorem point_mass_failure {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (hne : ∀ r, Nonempty (J r)) (m : ScalarMask R J) (r : R) (j k : J r)
    (hj : m r j = false) (hk : m r k = true)
    (valid : ∀ x y, Stochastic x → Stochastic y → Stochastic (breed m x y)) : False := by
  classical
  let point (i : J r) (u : J r) : ℝ := if u = i then 1 else 0
  let base : RowTable R J := fun s _ => (Fintype.card (J s) : ℝ)⁻¹
  let tab (i : J r) : RowTable R J := Function.update base r (point i)
  have own (i : J r) : tab i r = point i := by simp [tab]
  have other (i : J r) (s : R) (hs : s ≠ r) : tab i s = base s := by
    simp [tab, Function.update_of_ne hs]
  have htab (i : J r) : Stochastic (tab i) := by
    refine ⟨fun s u => ?_, fun s => ?_⟩
    · by_cases eq : s = r
      · subst s
        rw [own]
        unfold point
        split <;> norm_num
      · rw [other _ _ eq]
        simp [base]
    · by_cases eq : s = r
      · subst s
        simp [rowMass, own, point]
      · haveI := hne s
        have pos : 0 < Fintype.card (J s) := Fintype.card_pos
        simp [rowMass, other _ _ eq, base, ne_of_gt pos]
  have hjk : j ≠ k := by
    intro eq
    rw [eq, hk] at hj
    contradiction
  have combined : breed m (tab j) (tab k) r = fun u => point j u + point k u := by
    funext u
    by_cases huj : u = j
    · subst u
      simp [breed, own, point, hj, hjk]
    · by_cases huk : u = k
      · subst u
        simp [breed, own, point, hk, huj]
      · simp [breed, own, point, huj, huk]
  have h := (valid _ _ (htab j) (htab k)).2 r
  simp [rowMass, combined, Finset.sum_add_distrib, point] at h

/-- A scalar mask commutes universally with normalization exactly when it copies complete rows. -/
theorem row_mask_characterization {R : Type} {J : R → Type} [∀ r, Fintype (J r)]
    (hne : ∀ r, Nonempty (J r)) (m : ScalarMask R J) :
    (RowConstant m ↔ ∀ x y, RawValid x → RawValid y →
      RawValid (breed m x y) ∧ normalize (breed m x y) = breed m (normalize x) (normalize y)) ∧
    (RowConstant m ↔ ∀ x y, Stochastic x → Stochastic y → Stochastic (breed m x y)) := by
  have sto_to_rows (h : ∀ x y, Stochastic x → Stochastic y → Stochastic (breed m x y)) :
      RowConstant m := by
    intro r j k
    cases hj : m r j <;> cases hk : m r k
    · rfl
    · exact (point_mass_failure hne m r j k hj hk h).elim
    · exact (point_mass_failure hne m r k j hk hj h).elim
    · rfl
  have comm_to_sto
      (hc : ∀ x y, RawValid x → RawValid y →
        RawValid (breed m x y) ∧ normalize (breed m x y) = breed m (normalize x) (normalize y)) :
      ∀ x y, Stochastic x → Stochastic y → Stochastic (breed m x y) := by
    intro x y hx hy
    obtain ⟨hvalid, heq⟩ := hc x y (stochastic_raw x hx) (stochastic_raw y hy)
    rw [normalize_eq_self x hx, normalize_eq_self y hy] at heq
    rw [← heq]
    exact normalize_stochastic _ hvalid
  refine ⟨⟨breed_raw_and_normalize hne m, fun hc => sto_to_rows (comm_to_sto hc)⟩, ?_⟩
  exact ⟨fun hr => comm_to_sto (breed_raw_and_normalize hne m hr), sto_to_rows⟩

private theorem breed_in_box {R : Type} {J : R → Type} (m : ScalarMask R J)
    (x y lo hi : RowTable R J) (hx : WithinBox lo hi x) (hy : WithinBox lo hi y) :
    WithinBox lo hi (breed m x y) := by
  intro r j
  cases h : m r j
  · simpa [breed, h] using hx r j
  · simpa [breed, h] using hy r j

/-- The complementary child also inherits whole rows and both shared coordinatewise bounds. -/
theorem complementary_masks_and_bounds {R : Type} {J : R → Type}
    [∀ r, Fintype (J r)] (m : ScalarMask R J) (hrow : RowConstant m)
    (x y lo hi loEval hiEval : RowTable R J)
    (hx : RawValid x) (hy : RawValid y)
    (hxb : WithinBox lo hi x) (hyb : WithinBox lo hi y)
    (hxe : WithinBox loEval hiEval (normalize x))
    (hye : WithinBox loEval hiEval (normalize y)) :
    RowConstant (complement m) ∧
    (∀ c ∈ ({m, complement m} : Set (ScalarMask R J)),
      WithinBox lo hi (breed c x y) ∧ WithinBox loEval hiEval (normalize (breed c x y))) := by
  have hcomp : RowConstant (complement m) := fun r j k => congrArg Bool.not (hrow r j k)
  have hne (r : R) : Nonempty (J r) := by
    by_contra! h
    have := hx.2 r
    simp [rowMass] at this
  refine ⟨hcomp, fun c hc => ⟨breed_in_box c x y lo hi hxb hyb, ?_⟩⟩
  have hc' : RowConstant c := by
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact hrow
    · rw [Set.mem_singleton_iff.mp hc]
      exact hcomp
  rw [(breed_raw_and_normalize hne c hc' x y hx hy).2]
  exact breed_in_box c _ _ _ _ hxe hye

end RowCrossover
