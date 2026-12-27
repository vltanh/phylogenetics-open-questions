import TopologicalKelly.Defs

namespace TopologicalKelly

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {X : Finset ℕ} {ends : E → ℕ × ℕ} {a b p x : ℕ}

theorem degree_zero_of_fresh (s : E → Bool) (v : ℕ)
    (hf : ∀ e, (ends e).1 ≠ v ∧ (ends e).2 ≠ v) :
    degree ends s v = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  simp [hit, (hf e).1, (hf e).2]

theorem edgeBag_fresh (s : E → Bool) (v : ℕ)
    (hf : ∀ e, (ends e).1 ≠ v ∧ (ends e).2 ≠ v) :
    Fresh v (edgeBag ends s) := by
  intro q hq
  rcases Multiset.mem_map.mp hq with ⟨e, _, rfl⟩
  exact hf e

/-- The central local fact: an unused pendant edge leaves either both path
edges selected, or neither.  Selecting exactly one would create an unlabelled
degree-one vertex at `p`. -/
theorem synchronized (g : SeriesGeometry X ends a b p x)
    (s : SeriesSupport E) (hs : seriesGood X ends a b p x s) :
    s.2.1 = s.2.2.1 := by
  have hz := degree_zero_of_fresh (ends := ends) s.1 p g.fresh_p
  have hp : seriesDegree ends a b p x s p ≠ 1 := by
    intro h
    exact g.internal_not_mem (hs.1 p h)
  have hp' : bit s.2.1 + bit s.2.2.1 ≠ 1 := by
    simpa [seriesDegree, hit, hz, hs.2, bit, g.a_ne_p, g.b_ne_p] using hp
  cases h₁ : s.2.1 <;> cases h₂ : s.2.2.1 <;> simp_all [bit]

theorem collapse_expand (s : CardSupport E) : collapse (expand s) = s := by
  rfl

theorem expand_collapse (s : SeriesSupport E)
    (hpair : s.2.1 = s.2.2.1) (hpendant : s.2.2.2 = false) :
    expand (collapse s) = s := by
  rcases s with ⟨s, l, r, t⟩
  simp only at hpair hpendant
  subst r
  subst t
  rfl

theorem expand_degree_away (s : CardSupport E) (v : ℕ) (hv : v ≠ p) :
    seriesDegree ends a b p x (expand s) v = cardDegree ends a b s v := by
  cases hs : s.2 <;>
    simp [seriesDegree, cardDegree, expand, hit, Ne.symm hv, bit, hs, Nat.add_assoc]

theorem expand_degree_at (g : SeriesGeometry X ends a b p x)
    (s : CardSupport E) :
    seriesDegree ends a b p x (expand s) p = 2 * bit s.2 := by
  have hz := degree_zero_of_fresh (ends := ends) s.1 p g.fresh_p
  cases h : s.2 <;>
    simp [seriesDegree, expand, hit, bit, hz, g.a_ne_p, g.b_ne_p, h]

theorem card_degree_p (g : SeriesGeometry X ends a b p x)
    (s : CardSupport E) : cardDegree ends a b s p = 0 := by
  have hz := degree_zero_of_fresh (ends := ends) s.1 p g.fresh_p
  simp [cardDegree, hit, hz, g.a_ne_p, g.b_ne_p]

theorem card_degree_x (g : SeriesGeometry X ends a b p x)
    (s : CardSupport E) : cardDegree ends a b s x = 0 := by
  have hz := degree_zero_of_fresh (ends := ends) s.1 x g.fresh_x
  simp [cardDegree, hit, hz, g.a_ne_x, g.b_ne_x]

theorem expand_good (g : SeriesGeometry X ends a b p x)
    (s : CardSupport E) (hs : cardGood X ends a b x s) :
    seriesGood X ends a b p x (expand s) := by
  constructor
  · intro v hv
    by_cases hp : v = p
    · subst v
      rw [expand_degree_at g s] at hv
      omega
    · rw [expand_degree_away s v hp] at hv
      exact (Finset.mem_erase.mp (hs v hv)).2
  · rfl

theorem collapse_good (g : SeriesGeometry X ends a b p x)
    (s : SeriesSupport E) (hs : seriesGood X ends a b p x s) :
    cardGood X ends a b x (collapse s) := by
  have he : expand (collapse s) = s :=
    expand_collapse s (synchronized g s hs) hs.2
  intro v hv
  have hvp : v ≠ p := by
    intro h
    subst v
    rw [card_degree_p g (collapse s)] at hv
    omega
  have hvx : v ≠ x := by
    intro h
    subst v
    rw [card_degree_x g (collapse s)] at hv
    omega
  apply Finset.mem_erase.mpr
  refine ⟨hvx, hs.1 v ?_⟩
  rw [← he, expand_degree_away (collapse s) v hvp]
  exact hv

/-- An actual equivalence of indexed edge selections in the two graphs. -/
noncomputable def suppressionEquiv (g : SeriesGeometry X ends a b p x) :
    {s : SeriesSupport E // seriesGood X ends a b p x s} ≃
      {s : CardSupport E // cardGood X ends a b x s} where
  toFun s := ⟨collapse s.1, collapse_good g s.1 s.2⟩
  invFun s := ⟨expand s.1, expand_good g s.1 s.2⟩
  left_inv s := by
    apply Subtype.ext
    exact expand_collapse s.1 (synchronized g s.1 s.2) s.2.2
  right_inv s := by
    apply Subtype.ext
    rfl

theorem expand_used (g : SeriesGeometry X ends a b p x) (s : CardSupport E) :
    used X (seriesDegree ends a b p x (expand s)) =
      used (X.erase x) (cardDegree ends a b s) := by
  ext v
  simp only [used, Finset.mem_filter, Finset.mem_erase]
  by_cases hp : v = p
  · subst v
    simp [g.internal_not_mem]
  · rw [show seriesDegree ends a b p x (expand s) v = cardDegree ends a b s v
        from expand_degree_away s v hp]
    by_cases hx : v = x
    · subst v
      simp [card_degree_x g s]
    · simp [hx]

theorem expand_topological (g : SeriesGeometry X ends a b p x)
    (s : CardSupport E) :
    Topological X (cardBag ends a b s) (seriesBag ends a b p x (expand s)) := by
  rcases s with ⟨s, t⟩
  cases t with
  | false =>
      simpa [cardBag, seriesBag, expand] using
        Topological.refl (X := X) (edgeBag ends s)
  | true =>
      simpa [cardBag, seriesBag, expand] using
        Topological.series (X := X) (edgeBag ends s) a b p g.internal_not_mem
          (edgeBag_fresh s p g.fresh_p) g.a_ne_p g.b_ne_p

theorem invariant_expand (g : SeriesGeometry X ends a b p x)
    (w : EdgeBag → ℤ) (hw : Invariant X w) (s : CardSupport E) :
    w (cardBag ends a b s) = w (seriesBag ends a b p x (expand s)) :=
  hw _ _ (expand_topological g s)

theorem patternWeight_invariant (X : Finset ℕ) (H : EdgeBag) :
    Invariant X (patternWeight X H) := by
  classical
  intro B C hBC
  have hi : Topological X H B ↔ Topological X H C :=
    ⟨fun h => Topological.trans h hBC,
      fun h => Topological.trans h (Topological.symm hBC)⟩
  simp only [patternWeight, hi]

/-- Forgetting some terminal names can only coarsen the topological type. -/
theorem Topological.forget {Y : Finset ℕ} (hYX : Y ⊆ X) {B C : EdgeBag}
    (h : Topological X B C) : Topological Y B C := by
  induction h with
  | refl B => exact Topological.refl B
  | symm _ ih => exact Topological.symm ih
  | trans _ _ ih₁ ih₂ => exact Topological.trans ih₁ ih₂
  | flip B a b => exact Topological.flip B a b
  | rename B π hπ => exact Topological.rename B π (fun x hx => hπ x (hYX hx))
  | series B a b p hp hfresh hpa hpb =>
      exact Topological.series B a b p (fun hy => hp (hYX hy)) hfresh hpa hpb

theorem unlabelled_pattern_invariant (X : Finset ℕ) (H : EdgeBag) :
    Invariant X (patternWeight ∅ H) := by
  intro B C h
  exact patternWeight_invariant ∅ H B C
    (Topological.forget (Finset.empty_subset X) h)

/-- No suppression is needed when the leaf is attached directly to a vertex
which remains in the card. -/
theorem plain_supported_iff (g : PlainGeometry X ends p x) (s : E → Bool) :
    Supported X (plainDegree ends p x (s, false)) ↔
      Supported (X.erase x) (degree ends s) := by
  have hx := degree_zero_of_fresh (ends := ends) s x g.fresh_x
  constructor
  · intro hs v hv
    apply Finset.mem_erase.mpr
    constructor
    · intro h
      subst v
      omega
    · exact hs v (by simpa [plainDegree, bit] using hv)
  · intro hs v hv
    exact (Finset.mem_erase.mp (hs v (by simpa [plainDegree, bit] using hv))).2

noncomputable def plainEquiv (g : PlainGeometry X ends p x) :
    {s : CardSupport E // plainGood X ends p x s} ≃
      {s : E → Bool // Supported (X.erase x) (degree ends s)} where
  toFun s := ⟨s.1.1, (plain_supported_iff g s.1.1).mp (by
    have supported := s.2.1
    change Supported X (plainDegree ends p x (s.1.1, s.1.2)) at supported
    simpa only [s.2.2] using supported)⟩
  invFun s := ⟨(s.1, false), (plain_supported_iff g s.1).mpr s.2, rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact s.2.2.symm
  right_inv s := by
    apply Subtype.ext
    rfl

end TopologicalKelly
