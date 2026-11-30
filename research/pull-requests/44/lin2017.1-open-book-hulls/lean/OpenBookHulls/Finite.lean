import OpenBookHulls.Main

namespace OpenBookHulls

variable {d k m : ℕ} (D : Sample d k m)

theorem reach_in_convex {C : Fin k → Set (Point d)} (hC : BookConvex C)
    (hD : ContainsSample D C) {n : ℕ} {i : Fin k} {p : Point d}
    (hp : Reach D n i p) : p ∈ C i := by
  induction hp with
  | initial h => exact hD _ h
  | keep h ih => exact ih
  | relabel h hz ih => exact hC.spine _ _ _ ih hz
  | within hp hq hz ihp ihq => exact (hC.page_convex _).segment_subset ihp ihq hz
  | across hij hp hq hp0 hq0 hz ihp ihq =>
      exact (hC.page_convex _).segment_subset ihp
        (hC.cross _ _ _ _ _ hij ihp ihq hp0 hq0) hz
  | atSpine hij hp hq hp0 hq0 ihp ihq =>
      exact hC.cross _ _ _ _ _ hij ihp ihq hp0 hq0

theorem reach_in_hull {n : ℕ} {i : Fin k} {p : Point d}
    (hp : Reach D n i p) : p ∈ geodesicHull D i := by
  intro C hC hD
  exact reach_in_convex D hC hD hp

theorem reach_mono {n N : ℕ} (h : n ≤ N) {i : Fin k} {p : Point d}
    (hp : Reach D n i p) : Reach D N i p := by
  induction N, h using Nat.le_induction with
  | base => exact hp
  | succ N h ih => exact Reach.keep ih

theorem generator_reach_one {i : Fin k} {p : Point d}
    (hp : p ∈ generators D i) : Reach D 1 i p := by
  classical
  rcases Finset.mem_union.1 hp with hp | hp
  · exact Reach.keep (Reach.initial hp)
  · rcases (mem_crossings D).1 hp with ⟨a, b, hab, ha, hb, rfl⟩
    exact Reach.atSpine hab
      (Reach.initial ((mem_original D).2 ⟨a, rfl, Or.inl rfl⟩))
      (Reach.initial ((mem_original D).2 ⟨b, rfl, Or.inl rfl⟩)) ha hb

/-- A deliberately conservative uniform depth bound: an r-vertex Euclidean polytope
whose vertices are present by stage n is present by stage n+r. -/
theorem finite_hull_reach (s : Finset (Point d)) {n : ℕ} {i : Fin k}
    (hs : ∀ p ∈ s, Reach D n i p) {p : Point d}
    (hp : p ∈ convexHull ℝ (s : Set (Point d))) : Reach D (n + s.card) i p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp at hp
  | @insert a s ha ih =>
      have has : Reach D n i a := hs a (Finset.mem_insert_self _ _)
      have hss : ∀ z ∈ s, Reach D n i z := fun z hz => hs z (Finset.mem_insert_of_mem hz)
      by_cases hempty : s = ∅
      · subst s
        have hpa : p = a := by simpa using hp
        subst p
        simpa using Reach.keep has
      · have hnonempty : (s : Set (Point d)).Nonempty := by
          simpa using Finset.nonempty_iff_ne_empty.mpr hempty
        have hp' : p ∈ convexJoin ℝ {a} (convexHull ℝ (s : Set (Point d))) := by
          simpa only [Finset.coe_insert, convexHull_insert hnonempty] using hp
        rcases mem_convexJoin.1 hp' with ⟨a', ha', b, hb, hseg⟩
        have haa : a' = a := Set.mem_singleton_iff.mp ha'
        subst a'
        have hb' := ih hss hb
        have ha' := reach_mono D (Nat.le_add_right n s.card) has
        have hz := Reach.within ha' hb' hseg
        simpa only [Finset.card_insert_of_notMem ha, Nat.add_assoc] using hz

theorem local_depth {i : Fin k} {p : Point d} (hp : p ∈ geodesicHull D i) :
    Reach D (1 + (generators D i).card) i p := by
  rw [hull_formula] at hp
  exact finite_hull_reach D (generators D i) (fun p hp => generator_reach_one D hp) hp

theorem generator_card_bound (i : Fin k) : (generators D i).card ≤ m + m * m := by
  classical
  have hO : (original D i).card ≤ m := by
    calc
      _ ≤ (Finset.univ.filter fun a => D.page a = i ∨ (D.point a).2 = 0).card :=
        Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have hX : (crossings D).card ≤ m * m := by
    calc
      _ ≤ (crossPairs D).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
      _ = m * m := by simp
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hO hX)

/-- Finite termination, not merely convergence to the closed convex hull. -/
theorem finite_termination (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ Reach D (1 + m + m * m) i p := by
  constructor
  · intro hp
    apply reach_mono D (show 1 + (generators D i).card ≤ 1 + m + m * m by
      have h := generator_card_bound D i
      omega)
    exact local_depth D hp
  · exact reach_in_hull D

/-- Carathéodory improves the uniform bound to one depending only on spine dimension. -/
theorem dimension_termination (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ Reach D (d + 3) i p := by
  classical
  constructor
  · intro hp
    rw [hull_formula] at hp
    change p ∈ convexHull ℝ (generators D i : Set (Point d)) at hp
    rw [convexHull_eq_union] at hp
    simp only [Set.mem_iUnion, exists_prop] at hp
    rcases hp with ⟨s, hs, hind, hp⟩
    have hcard : s.card ≤ d + 2 := by
      have h : s.card ≤
          Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → Point d))) + 1 := by
        simpa using hind.card_le_finrank_succ
      have hv : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → Point d))) ≤
          Module.finrank ℝ (Point d) := Submodule.finrank_le _
      have hd : Module.finrank ℝ (Point d) = d + 1 := by
        simp [Point, Module.finrank_pi]
      rw [hd] at hv
      omega
    have hr : Reach D (1 + s.card) i p :=
      finite_hull_reach D s (fun z hz => generator_reach_one D (hs hz)) hp
    exact reach_mono D (by omega) hr
  · exact reach_in_hull D

/-- Exact LP membership: nonnegative generator weights, one normalization equation,
and one equation in each of the d+1 page coordinates. -/
theorem hull_membership_lp (i : Fin k) (p : Point d) :
    p ∈ geodesicHull D i ↔ ∃ w : Point d → ℝ,
      (∀ z ∈ generators D i, 0 ≤ w z) ∧
      (∑ z ∈ generators D i, w z) = 1 ∧
      (∑ z ∈ generators D i, w z • z) = p := by
  classical
  rw [hull_formula]
  exact Finset.mem_convexHull'

theorem page_hull_compact (i : Fin k) : IsCompact (geodesicHull D i) := by
  rw [hull_formula]
  exact (generators D i).finite_toSet.isCompact_convexHull ℝ

theorem page_hull_closed (i : Fin k) : IsClosed (geodesicHull D i) :=
  (page_hull_compact D i).isClosed

theorem continuous_embed (i : Fin k) : Continuous (embed (d := d) i) := by
  apply Continuous.prodMk continuous_fst
  apply continuous_pi
  intro j
  by_cases h : i = j
  · simpa only [embed, h, if_true] using
      (continuous_snd : Continuous fun p : Point d => p.2)
  · simpa only [embed, h, if_false] using
      (continuous_const : Continuous fun _ : Point d => (0 : ℝ))

theorem embedded_hull_compact : IsCompact (embeddedHull D) := by
  apply isCompact_iUnion
  intro i
  exact (page_hull_compact D i).image (continuous_embed i)

theorem embedded_hull_closed : IsClosed (embeddedHull D) :=
  (embedded_hull_compact D).isClosed

end OpenBookHulls
