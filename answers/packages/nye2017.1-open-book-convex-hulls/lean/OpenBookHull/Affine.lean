import OpenBookHull.Hull

namespace OpenBookHull

variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem cross_mem_affine (Q : AffineSubspace ℝ (Vec d)) (p q : Chart d)
    (hp : p.1 ∈ Q) (hq : q.1 ∈ Q) (hr : p.2 + q.2 ≠ 0) : cross p q ∈ Q := by
  have h := Q.smul_vsub_vadd_mem (p.2 / (p.2 + q.2)) hq hp hp
  change (p.2 / (p.2 + q.2)) • (q.1 - p.1) + p.1 ∈ Q at h
  have heq : cross p q = (p.2 / (p.2 + q.2)) • (q.1 - p.1) + p.1 := by
    ext i
    change (q.2 * p.1 i + p.2 * q.1 i) / (p.2 + q.2) =
      p.2 / (p.2 + q.2) * (q.1 i - p.1 i) + p.1 i
    field_simp [hr]
    ring
  simpa only [heq] using h

/-- The three-crossing recovery identity, expressed in an arbitrary affine
subspace. It is valid in every spine dimension and for arbitrary positive radii. -/
theorem recover_projection (Q : AffineSubspace ℝ (Vec d)) (p q r : Chart d)
    (hp : 0 < p.2) (hq : 0 < q.2) (hr : 0 < r.2)
    (hpq : cross p q ∈ Q) (hpr : cross p r ∈ Q) (hqr : cross q r ∈ Q) :
    p.1 ∈ Q := by
  let a := (p.2 + q.2) / (2 * q.2)
  let b := (p.2 + r.2) / (2 * r.2)
  have h1 := Q.smul_vsub_vadd_mem a hpq hqr hqr
  have h2 := Q.smul_vsub_vadd_mem b hpr hqr h1
  change b • (cross p r - cross q r) +
    (a • (cross p q - cross q r) + cross q r) ∈ Q at h2
  have heq : b • (cross p r - cross q r) +
      (a • (cross p q - cross q r) + cross q r) = p.1 := by
    ext i
    change b * (cross p r i - cross q r i) +
      (a * (cross p q i - cross q r i) + cross q r i) = p.1 i
    dsimp [a, b, cross]
    field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hr,
      ne_of_gt (add_pos hp hq), ne_of_gt (add_pos hp hr), ne_of_gt (add_pos hq hr)]
    ring
  simpa only [heq] using h2

theorem spine_affineSpan_le :
    affineSpan ℝ (spineHull A) ≤ affineSpan ℝ (projections A) := by
  apply affineSpan_le.2
  intro x hx
  apply hull_min ?_ (affineSpan ℝ (projections A)).convex hx
  intro z hz
  rcases hz with ⟨j, hj⟩ | ⟨i, j, p, q, hij, hp, hq, hpr, hqr, rfl⟩
  · exact subset_affineSpan ℝ _ ⟨j, lift z, hj, rfl⟩
  · exact cross_mem_affine _ p q
      (subset_affineSpan ℝ _ ⟨i, p, hp, rfl⟩)
      (subset_affineSpan ℝ _ ⟨j, q, hq, rfl⟩)
      (ne_of_gt (add_pos hpr hqr))

theorem projection_mem_affine_spine (i j k : K) (p q r : Chart d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : p ∈ A i) (hq : q ∈ A j) (hr : r ∈ A k)
    (hpr : 0 < p.2) (hqr : 0 < q.2) (hrr : 0 < r.2) :
    p.1 ∈ affineSpan ℝ (spineHull A) := by
  apply recover_projection _ p q r hpr hqr hrr
  · exact subset_affineSpan ℝ _ (original_cross_mem i j p q hij hp hq hpr hqr)
  · exact subset_affineSpan ℝ _ (original_cross_mem i k p r hik hp hr hpr hrr)
  · exact subset_affineSpan ℝ _ (original_cross_mem j k q r hjk hq hr hqr hrr)

/-- Three occupied pages saturate the affine span of all input projections. -/
theorem spine_affineSpan_eq (hA : Nonnegative A) (T : ThreePages A) :
    affineSpan ℝ (spineHull A) = affineSpan ℝ (projections A) := by
  apply le_antisymm spine_affineSpan_le
  apply affineSpan_le.2
  rintro x ⟨j, p, hp, rfl⟩
  by_cases hz : p.2 = 0
  · exact subset_affineSpan ℝ _ (original_spine_mem j p.1
      (by rw [lift_fst_of_snd_eq_zero p hz]; exact hp))
  have hpos : 0 < p.2 := by
    rcases lt_or_eq_of_le (hA j p hp) with h | h
    · exact h
    · exact False.elim (hz h.symm)
  by_cases hji : j = T.i
  · subst j
    exact projection_mem_affine_spine T.i T.j T.k p T.q T.r
      T.pq T.pr T.qr hp T.hq T.hr hpos T.pos_q T.pos_r
  by_cases hjj : j = T.j
  · subst j
    exact projection_mem_affine_spine T.j T.i T.k p T.p T.r
      (Ne.symm T.pq) T.qr T.pr hp T.hp T.hr hpos T.pos_p T.pos_r
  · exact projection_mem_affine_spine j T.i T.j p T.p T.q
      hji hjj T.pq hp T.hp T.hq hpos T.pos_p T.pos_q

theorem affine_lift_into_page (j : K) {x : Vec d}
    (hx : x ∈ affineSpan ℝ (spineHull A)) :
    lift x ∈ affineSpan ℝ (pageHull A j) := by
  refine affineSpan_induction (p := fun x => lift x ∈ affineSpan ℝ (pageHull A j)) hx ?_ ?_
  · intro x hx
    exact subset_affineSpan ℝ _ (spine_mem_page j hx)
  · intro c u v w hu hv hw
    have h := (affineSpan ℝ (pageHull A j)).smul_vsub_vadd_mem c hu hv hw
    simpa [lift] using h

theorem page_projection_mem_affine (j : K) {p : Chart d} (hp : p ∈ pageHull A j) :
    p.1 ∈ affineSpan ℝ (projections A) := by
  induction hp with
  | @point p hp =>
      rcases hp with hp | ⟨x, hx, rfl⟩
      · exact subset_affineSpan ℝ _ ⟨j, p, hp, rfl⟩
      · exact spine_affineSpan_le (subset_affineSpan ℝ _ hx)
  | @mix p q hp hq a b ha hb hab ihp ihq =>
      exact (affineSpan ℝ (projections A)).convex ihp ihq ha hb hab

/-- The entire affine hull of each occupied page is a cylinder, giving the
dimension formula `affdim(projections)+1` by ordinary product linear algebra. -/
theorem page_affineSpan_iff (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) (p : Chart d) :
    p ∈ affineSpan ℝ (pageHull A j) ↔ p.1 ∈ affineSpan ℝ (projections A) := by
  constructor
  · intro hp
    refine affineSpan_induction (p := fun p => p.1 ∈ affineSpan ℝ (projections A)) hp ?_ ?_
    · intro p hp
      exact page_projection_mem_affine j hp
    · intro c u v w hu hv hw
      exact (affineSpan ℝ (projections A)).smul_vsub_vadd_mem c hu hv hw
  · intro hp
    have hpa : lift p.1 ∈ affineSpan ℝ (pageHull A j) :=
      affine_lift_into_page j (by simpa [spine_affineSpan_eq hA T] using hp)
    have haa : lift a.1 ∈ affineSpan ℝ (pageHull A j) :=
      affine_lift_into_page j (by
        rw [spine_affineSpan_eq hA T]
        exact subset_affineSpan ℝ _ ⟨j, a, ha, rfl⟩)
    have ha' : a ∈ affineSpan ℝ (pageHull A j) :=
      subset_affineSpan ℝ _ (Hull.point (Or.inl ha))
    have h := (affineSpan ℝ (pageHull A j)).smul_vsub_vadd_mem
      (p.2 / a.2) ha' haa hpa
    change (p.2 / a.2) • (a - lift a.1) + lift p.1 ∈ affineSpan ℝ (pageHull A j) at h
    have heq : (p.2 / a.2) • (a - lift a.1) + lift p.1 = p := by
      apply Prod.ext
      · ext i
        change p.2 / a.2 * (a.1 i - a.1 i) + p.1 i = p.1 i
        ring
      · change p.2 / a.2 * (a.2 - 0) + 0 = p.2
        field_simp [ne_of_gt har] <;> ring
    simpa only [heq] using h

theorem page_affineSpan_product (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    affineSpan ℝ (pageHull A j) =
      (affineSpan ℝ (projections A)).prod (⊤ : AffineSubspace ℝ ℝ) := by
  ext p
  simpa using page_affineSpan_iff hA T j a ha har p

/-- The numerical dimension consequence, using the finrank of the affine
direction as the usual affine dimension of a nonempty polytope. -/
theorem page_dimension_eq (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    Module.finrank ℝ (affineSpan ℝ (pageHull A j)).direction =
      Module.finrank ℝ (affineSpan ℝ (projections A)).direction + 1 := by
  have hQ : affineSpan ℝ (projections A) ≠ ⊥ := by
    intro hbot
    have hm := subset_affineSpan ℝ (projections A) ⟨j, a, ha, rfl⟩
    simpa [hbot] using hm
  rw [page_affineSpan_product hA T j a ha har,
    AffineSubspace.direction_prod_eq hQ (by simp), AffineSubspace.direction_top]
  let V := (affineSpan ℝ (projections A)).direction
  let e : (V.prod (⊤ : Submodule ℝ ℝ)) ≃ₗ[ℝ] (V × ℝ) :=
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, v.1.2)
      invFun := fun v => ⟨(v.1.1, v.2), ⟨v.1.2, by trivial⟩⟩
      left_inv := by intro v; apply Subtype.ext; rfl
      right_inv := by intro v; cases v; rfl
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  calc
    Module.finrank ℝ (V.prod (⊤ : Submodule ℝ ℝ)) = Module.finrank ℝ (V × ℝ) := e.finrank_eq
    _ = Module.finrank ℝ V + 1 := by rw [Module.finrank_prod]; simp

end OpenBookHull
