import OpenBookHull.Defs

namespace OpenBookHull

section OrdinaryHull
variable {E : Type*} [instAddCommGroupE : AddCommGroup E] [instModuleE : Module ℝ E] {S T : Set E}

theorem hull_convex : Convex ℝ {x | Hull S x} := by
  intro x hx y hy a b ha hb hab
  exact Hull.mix hx hy a b ha hb hab

theorem hull_min (hST : S ⊆ T) (hT : Convex ℝ T) :
    {x | Hull S x} ⊆ T := by
  intro x hx
  induction hx with
  | point hx => exact hST hx
  | @mix x y hx hy a b ha hb hab ihx ihy => exact hT ihx ihy ha hb hab

theorem hull_eq_convexHull (S : Set E) :
    {x | Hull S x} = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact hull_min (subset_convexHull ℝ S) (convex_convexHull ℝ S)
  · exact convexHull_min (fun _ hx => Hull.point hx) hull_convex

theorem hull_mono (hST : S ⊆ T) : {x | Hull S x} ⊆ {x | Hull T x} :=
  hull_min (fun _ hx => Hull.point (hST hx)) hull_convex

end OrdinaryHull

variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem cross_symm (p q : Chart d) : cross p q = cross q p := by
  ext i
  simp only [cross]
  congr 1 <;> ring

theorem cross_lift (x : Vec d) (q : Chart d) (hq : 0 < q.2) :
    cross (lift x) q = x := by
  ext i
  dsimp [cross, lift]
  field_simp [ne_of_gt hq] <;> ring

theorem lift_fst_of_snd_eq_zero (p : Chart d) (hz : p.2 = 0) : lift p.1 = p := by
  apply Prod.ext
  · rfl
  · exact hz.symm

/-- The linear-fractional map defined by a crossing preserves convex combinations
after an explicit reweighting. The fixed endpoint has positive radius. -/
theorem cross_mix (p q w : Chart d) (a b : ℝ)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hw : 0 < w.2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' = 1 ∧
      cross (a • p + b • q) w = a' • cross p w + b' • cross q w := by
  let D := a * p.2 + b * q.2 + w.2
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)) hw
  have hpw : p.2 + w.2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hp hw)
  have hqw : q.2 + w.2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hq hw)
  refine ⟨a * (p.2 + w.2) / D, b * (q.2 + w.2) / D,
    div_nonneg (mul_nonneg ha (add_nonneg hp hw.le)) hD.le,
    div_nonneg (mul_nonneg hb (add_nonneg hq hw.le)) hD.le, ?_, ?_⟩
  · rw [← add_div]
    apply (div_eq_one_iff_eq (ne_of_gt hD)).2
    dsimp [D]
    nlinarith
  · ext i
    change (w.2 * (a * p.1 i + b * q.1 i) +
        (a * p.2 + b * q.2) * w.1 i) / D =
      a * (p.2 + w.2) / D * ((w.2 * p.1 i + p.2 * w.1 i) / (p.2 + w.2)) +
      b * (q.2 + w.2) / D * ((w.2 * q.1 i + q.2 * w.1 i) / (q.2 + w.2))
    field_simp [ne_of_gt hD, hpw, hqw]
    ring

theorem hull_nonnegative {S : Set (Chart d)}
    (hS : ∀ p ∈ S, 0 ≤ p.2) {p : Chart d} (hp : Hull S p) : 0 ≤ p.2 := by
  induction hp with
  | point hp => exact hS _ hp
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      change 0 ≤ a * p.2 + b * q.2
      exact add_nonneg (mul_nonneg ha ihp) (mul_nonneg hb ihq)

theorem cross_hull_left {S : Set (Chart d)} {G : Set (Vec d)} (w : Chart d)
    (hw : 0 < w.2) (hS : ∀ p ∈ S, 0 ≤ p.2)
    (hbase : ∀ p ∈ S, Hull G (cross p w)) {p : Chart d} (hp : Hull S p) :
    Hull G (cross p w) := by
  induction hp with
  | point hp => exact hbase _ hp
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      obtain ⟨a', b', ha', hb', hab', heq⟩ := cross_mix p q w a b
        (hull_nonnegative hS hp) (hull_nonnegative hS hq) hw ha hb hab
      rw [heq]
      exact Hull.mix ihp ihq a' b' ha' hb' hab'

theorem pageSeeds_nonnegative (hA : Nonnegative A) (j : K) :
    ∀ p ∈ pageSeeds A j, 0 ≤ p.2 := by
  intro p hp
  rcases hp with hp | ⟨x, hx, rfl⟩
  · exact hA j p hp
  · exact le_rfl

theorem pageHull_nonnegative (hA : Nonnegative A) : Nonnegative (pageHull A) := by
  intro j p hp
  exact hull_nonnegative (pageSeeds_nonnegative hA j) hp

theorem original_spine_mem (j : K) (x : Vec d) (hx : lift x ∈ A j) :
    x ∈ spineHull A := Hull.point (Or.inl ⟨j, hx⟩)

theorem original_cross_mem (i j : K) (p q : Chart d) (hij : i ≠ j)
    (hp : p ∈ A i) (hq : q ∈ A j) (hpr : 0 < p.2) (hqr : 0 < q.2) :
    cross p q ∈ spineHull A :=
  Hull.point (Or.inr ⟨i, j, p, q, hij, hp, hq, hpr, hqr, rfl⟩)

theorem spine_mem_page (j : K) {x : Vec d} (hx : x ∈ spineHull A) :
    lift x ∈ pageHull A j := Hull.point (Or.inr ⟨x, hx, rfl⟩)

/-- A convex hull of nonnegative points has no new zero-height point except
convex combinations of its original zero-height points. -/
theorem zero_slice (hA : Nonnegative A) (j : K) {p : Chart d}
    (hp : p ∈ pageHull A j) (hz : p.2 = 0) : p.1 ∈ spineHull A := by
  revert hz
  induction hp with
  | @point p hp =>
      intro hz
      rcases hp with hp | ⟨x, hx, rfl⟩
      · exact original_spine_mem j p.1 (by rw [lift_fst_of_snd_eq_zero p hz]; exact hp)
      · exact hx
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      intro hz
      have hpr := hull_nonnegative (pageSeeds_nonnegative hA j) hp
      have hqr := hull_nonnegative (pageSeeds_nonnegative hA j) hq
      change a * p.2 + b * q.2 = 0 at hz
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        have hq0 : q.2 = 0 := by simpa [ha0, hb1] using hz
        simpa [ha0, hb1] using ihq hq0
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        have hp0 : p.2 = 0 := by simpa [hb0, ha1] using hz
        simpa [hb0, ha1] using ihp hp0
      have hprod1 : a * p.2 = 0 := by nlinarith [mul_nonneg ha hpr, mul_nonneg hb hqr]
      have hprod2 : b * q.2 = 0 := by nlinarith [mul_nonneg ha hpr, mul_nonneg hb hqr]
      have hp0 := (mul_eq_zero.mp hprod1).resolve_left ha0
      have hq0 := (mul_eq_zero.mp hprod2).resolve_left hb0
      exact Hull.mix (ihp hp0) (ihq hq0) a b ha hb hab

theorem spine_slice_iff (hA : Nonnegative A) (j : K) (x : Vec d) :
    lift x ∈ pageHull A j ↔ x ∈ spineHull A :=
  ⟨fun hx => zero_slice hA j hx rfl, spine_mem_page j⟩

theorem unoccupied_page_eq (hA : Nonnegative A) (j : K)
    (hj : ∀ p ∈ A j, p.2 = 0) : pageHull A j = lift '' spineHull A := by
  apply Set.Subset.antisymm
  · intro p hp
    have hz : p.2 = 0 := by
      induction hp with
      | @point p hp =>
          rcases hp with hp | ⟨x, hx, rfl⟩
          · exact hj p hp
          · rfl
      | @mix p q hp hq a b ha hb hab ihp ihq =>
          change a * p.2 + b * q.2 = 0
          rw [ihp, ihq]
          ring
    exact ⟨p.1, zero_slice hA j hp hz, lift_fst_of_snd_eq_zero p hz⟩
  · rintro p ⟨x, hx, rfl⟩
    exact spine_mem_page j hx

theorem cross_page_original (hA : Nonnegative A) (i j : K) (hij : i ≠ j)
    (q : Chart d) (hq : q ∈ A j) (hqr : 0 < q.2) {p : Chart d}
    (hp : p ∈ pageHull A i) : cross p q ∈ spineHull A := by
  apply cross_hull_left q hqr (pageSeeds_nonnegative hA i) ?_ hp
  intro p hp
  rcases hp with hp | ⟨x, hx, rfl⟩
  · by_cases hz : p.2 = 0
    · have heq : p = lift p.1 := (lift_fst_of_snd_eq_zero p hz).symm
      rw [heq, cross_lift _ _ hqr]
      exact original_spine_mem i p.1 (by simpa [← heq] using hp)
    · have hpr : 0 < p.2 := by
        rcases lt_or_eq_of_le (hA i p hp) with h | h
        · exact h
        · exact False.elim (hz h.symm)
      exact original_cross_mem i j p q hij hp hq hpr hqr
  · simpa only [cross_lift _ _ hqr] using! hx

theorem cross_pages (hA : Nonnegative A) (i j : K) (hij : i ≠ j)
    (p q : Chart d) (hp : p ∈ pageHull A i) (hq : q ∈ pageHull A j)
    (hpr : 0 < p.2) (hqr : 0 < q.2) : cross p q ∈ spineHull A := by
  rw [cross_symm p q]
  apply cross_hull_left p hpr (pageSeeds_nonnegative hA j) ?_ hq
  intro q hq
  rcases hq with hq | ⟨x, hx, rfl⟩
  · by_cases hz : q.2 = 0
    · have heq : q = lift q.1 := (lift_fst_of_snd_eq_zero q hz).symm
      rw [heq, cross_lift _ _ hpr]
      exact original_spine_mem j q.1 (by simpa [← heq] using hq)
    · have hqr' : 0 < q.2 := by
        rcases lt_or_eq_of_le (hA j q hq) with h | h
        · exact h
        · exact False.elim (hz h.symm)
      rw [cross_symm q p]
      exact cross_page_original hA i j hij q hq hqr' hp
  · simpa only [cross_lift _ _ hpr] using! hx

theorem pageHull_bookConvex (hA : Nonnegative A) : BookConvex (pageHull A) where
  nonnegative := pageHull_nonnegative hA
  convex_page _ := hull_convex
  spine i j x hx := spine_mem_page j ((spine_slice_iff hA i x).1 hx)
  crossing i j p q hij hp hq hpr hqr :=
    spine_mem_page i (cross_pages hA i j hij p q hp hq hpr hqr)

theorem spineHull_min {Q : K → Set (Chart d)} (hQ : BookConvex Q)
    (hAQ : ∀ i, A i ⊆ Q i) (j : K) {x : Vec d} (hx : x ∈ spineHull A) :
    lift x ∈ Q j := by
  induction hx with
  | @point x hx =>
      rcases hx with ⟨i, hi⟩ | ⟨i, k, p, q, hik, hp, hq, hpr, hqr, rfl⟩
      · exact hQ.spine i j _ (hAQ i hi)
      · exact hQ.spine i j _ (hQ.crossing i k p q hik (hAQ i hp) (hAQ k hq) hpr hqr)
  | @mix x y hx hy a b ha hb hab ihx ihy =>
      have h := hQ.convex_page j ihx ihy ha hb hab
      simpa [lift] using h

theorem pageHull_min {Q : K → Set (Chart d)} (hQ : BookConvex Q)
    (hAQ : ∀ i, A i ⊆ Q i) (j : K) : pageHull A j ⊆ Q j := by
  apply hull_min ?_ (hQ.convex_page j)
  intro p hp
  rcases hp with hp | ⟨x, hx, rfl⟩
  · exact hAQ j hp
  · exact spineHull_min hQ hAQ j hx

/-- Exact characterization, without taking a topological closure. -/
theorem bookHull_eq_pageHull (hA : Nonnegative A) (j : K) :
    bookHull A j = pageHull A j := by
  apply Set.Subset.antisymm
  · intro p hp
    exact hp (pageHull A) (pageHull_bookConvex hA)
      (fun _ _ ha => Hull.point (Or.inl ha))
  · intro p hp Q hQ hAQ
    exact pageHull_min hQ hAQ j hp

/-- The spine convexification may be flattened, leaving only finitely many
original spine points and cross-page pair crossings for finite input. -/
theorem pageHull_finite_generators (j : K) :
    pageHull A j = {p | Hull (finitePageSeeds A j) p} := by
  apply Set.Subset.antisymm
  · apply hull_min ?_ hull_convex
    intro p hp
    rcases hp with hp | ⟨x, hx, rfl⟩
    · exact Hull.point (Or.inl hp)
    · induction hx with
      | @point x hx => exact Hull.point (Or.inr ⟨x, hx, rfl⟩)
      | @mix x y hx hy a b ha hb hab ihx ihy =>
          have h := Hull.mix ihx ihy a b ha hb hab
          simpa [lift] using h
  · apply hull_mono
    intro p hp
    rcases hp with hp | ⟨x, hx, rfl⟩
    · exact Or.inl hp
    · exact Or.inr ⟨x, Hull.point hx, rfl⟩

theorem bookHull_polytope (hA : Nonnegative A) (j : K) :
    bookHull A j = convexHull ℝ (finitePageSeeds A j) := by
  rw [bookHull_eq_pageHull hA, pageHull_finite_generators, hull_eq_convexHull]

theorem bookHull_isCompact (hA : Nonnegative A) (j : K)
    (hF : (finitePageSeeds A j).Finite) : IsCompact (bookHull A j) := by
  rw [bookHull_polytope hA j]
  exact hF.isCompact_convexHull ℝ

theorem bookHull_isClosed (hA : Nonnegative A) (j : K)
    (hF : (finitePageSeeds A j).Finite) : IsClosed (bookHull A j) :=
  (bookHull_isCompact hA j hF).isClosed

theorem data_nonnegative {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) :
    Nonnegative (dataFibres page x r) := by
  rintro j p ⟨a, ha, rfl⟩
  exact hr a

theorem data_spineSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) :
    (spineSeeds (dataFibres page x r)).Finite := by
  apply Set.Finite.union
  · apply (Set.finite_range x).subset
    rintro z ⟨j, a, ha, heq⟩
    exact ⟨a, by simpa [lift] using (congrArg Prod.fst heq).symm⟩
  · apply (Set.finite_range
      (fun ab : Fin n × Fin n => cross (x ab.1, r ab.1) (x ab.2, r ab.2))).subset
    rintro z ⟨i, j, p, q, hij, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hp, hq, hz⟩
    exact ⟨(a, b), hz.symm⟩

theorem data_pageSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (j : Fin k) :
    (finitePageSeeds (dataFibres page x r) j).Finite := by
  apply Set.Finite.union
  · apply (Set.finite_range (fun a => (x a, r a))).subset
    rintro p ⟨a, ha, rfl⟩
    exact ⟨a, rfl⟩
  · exact (data_spineSeeds_finite page x r).image lift

theorem finite_data_compact {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsCompact (bookHull (dataFibres page x r) j) :=
  bookHull_isCompact (data_nonnegative page x r hr) j (data_pageSeeds_finite page x r j)

theorem finite_data_closed {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsClosed (bookHull (dataFibres page x r) j) :=
  (finite_data_compact page x r hr j).isClosed

end OpenBookHull
