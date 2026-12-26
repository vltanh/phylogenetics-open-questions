import SymmetricMean.Population

noncomputable section
namespace SymmetricMean
open MeasureTheory

lemma isAuto_symm (bs : List ℕ) (g : Equiv.Perm (Leaves bs)) (hg : IsAuto bs g) :
    IsAuto bs g.symm := by
  classical
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨p,e,he,hform⟩ := hg
    refine ⟨p.symm, fun j => (e (p.symm j)).symm, fun j => ih _ (he _), ?_⟩
    intro x
    change Equiv.Perm (Fin b × Leaves bs) at g
    change Fin b × Leaves bs at x
    apply g.injective
    calc
      g (g.symm x) = x := g.apply_symm_apply x
      _ = g (p.symm x.1, (e (p.symm x.1)).symm x.2) := by
        exact (by simp : x = (p (p.symm x.1), e (p.symm x.1) ((e (p.symm x.1)).symm x.2))).trans
          (hform (p.symm x.1, (e (p.symm x.1)).symm x.2)).symm

/-- Every source cylinder has a depth, and every depth-clade is a cylinder. -/
theorem cylinder_iff_level (bs : List ℕ) (S : Finset (Leaves bs)) :
    Cylinder bs S ↔ ∃ d : ℕ, AtLevel bs d S := by
  induction bs with
  | nil =>
    constructor
    · intro h; exact ⟨0,h⟩
    · rintro ⟨d,hd⟩
      cases d with
      | zero => exact hd
      | succ d => exact False.elim hd
  | cons b bs ih =>
    constructor
    · rintro (h | ⟨i,A,hA,hS⟩)
      · exact ⟨0,h⟩
      · obtain ⟨d,hd⟩ := (ih A).mp hA
        exact ⟨d+1,i,A,hd,hS⟩
    · rintro ⟨d,hd⟩
      cases d with
      | zero => exact Or.inl hd
      | succ d =>
        obtain ⟨i,A,hA,hS⟩ := hd
        exact Or.inr ⟨i,A,(ih A).mpr ⟨d,hA⟩,hS⟩

/-- Literal automorphisms act transitively on each full source level. -/
theorem level_transitive (bs : List ℕ) (d : ℕ) (S T : Finset (Leaves bs))
    (hS : AtLevel bs d S) (hT : AtLevel bs d T) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ S.image g = T := by
  classical
  induction bs generalizing d with
  | nil =>
    cases d with
    | zero =>
      refine ⟨Equiv.refl _,isAuto_id [],?_⟩
      change S = Finset.univ at hS
      change T = Finset.univ at hT
      simpa [hS,hT]
    | succ d => exact False.elim hS
  | cons b bs ih =>
    cases d with
    | zero =>
      refine ⟨Equiv.refl _,isAuto_id (b :: bs),?_⟩
      change S = Finset.univ at hS
      change T = Finset.univ at hT
      simp [hS,hT]
    | succ d =>
      obtain ⟨i,A,hA,rfl⟩ := hS
      obtain ⟨j,B,hB,rfl⟩ := hT
      obtain ⟨e,he,heAB⟩ := ih d A B hA hB
      let p : Equiv.Perm (Fin b) := Equiv.swap i j
      refine ⟨Equiv.prodCongr p e,isAuto_prod b bs p e he,?_⟩
      change ((A.image fun x : Leaves bs => (i,x)).image (Equiv.prodCongr p e)) =
        B.image (fun x : Leaves bs => (j,x))
      rw [← heAB,Finset.image_image,Finset.image_image]
      apply Finset.image_congr
      intro x hx
      simp [p]

/-- Every automorphism preserves the exact depth of a source clade. -/
theorem auto_image_level (bs : List ℕ) (d : ℕ) (S : Finset (Leaves bs))
    (hS : AtLevel bs d S) (g : Equiv.Perm (Leaves bs)) (hg : IsAuto bs g) :
    AtLevel bs d (S.image g) := by
  classical
  induction bs generalizing d with
  | nil =>
    cases d with
    | zero =>
      change S = Finset.univ at hS
      change S.image g = Finset.univ
      rw [hS]
      ext x; simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_image.mpr ⟨g.symm x, Finset.mem_univ _, by simp⟩
    | succ d => exact False.elim hS
  | cons b bs ih =>
    cases d with
    | zero =>
      change S = Finset.univ at hS
      change S.image g = Finset.univ
      rw [hS]
      ext x; simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_image.mpr ⟨g.symm x,Finset.mem_univ _,by simp⟩
    | succ d =>
      obtain ⟨i,A,hA,rfl⟩ := hS
      obtain ⟨p,e,he,hform⟩ := hg
      refine ⟨p i,A.image (e i),ih d A hA (e i) (he i),?_⟩
      change ((A.image fun x : Leaves bs => (i,x)).image
        (fun z : Fin b × Leaves bs => (g z : Fin b × Leaves bs))) =
        (A.image (e i)).image (fun x : Leaves bs => (p i,x))
      rw [Finset.image_image,Finset.image_image]
      apply Finset.image_congr
      intro x hx
      exact hform (i,x)

/-- Fixed trees have a single edge length for each depth. -/
theorem fixed_level_lengths (bs : List ℕ) (T : CladeTree (Leaves bs))
    (hfix : FixedTree bs T) (d : ℕ) (A B : Finset (Leaves bs))
    (hA : AtLevel bs d A) (hB : AtLevel bs d B) : T.length A = T.length B := by
  obtain ⟨g,hg,hgAB⟩ := level_transitive bs d A B hA hB
  rw [← hgAB]
  exact (hfix g hg A).symm

/-- Complete fixed-tree characterization: source support and constant lengths
    on each level are both necessary and sufficient. -/
theorem fixed_tree_iff_levels (bs : List ℕ) (T : CladeTree (Leaves bs)) :
    FixedTree bs T ↔
      (∀ S, 0 < T.length S → Cylinder bs S) ∧
      (∀ d A B, AtLevel bs d A → AtLevel bs d B → T.length A = T.length B) := by
  classical
  constructor
  · intro h
    exact ⟨fixed_tree_refines bs T h, fixed_level_lengths bs T h⟩
  · rintro ⟨hsupport,hlevels⟩ g hg S
    by_cases hS : Cylinder bs S
    · obtain ⟨d,hd⟩ := (cylinder_iff_level bs S).mp hS
      exact (hlevels d S (S.image g) hd (auto_image_level bs d S hd g hg)).symm
    · have hz : T.length S = 0 := by
        apply le_antisymm _ (T.nonnegative _)
        exact le_of_not_gt (fun hp => hS (hsupport S hp))
      have hi : ¬ Cylinder bs (S.image g) := by
        intro hc
        have hh := auto_image_cylinder bs (S.image g) hc g.symm (isAuto_symm bs g hg)
        apply hS
        have identity : (⇑g.symm ∘ ⇑g) = id := funext g.symm_apply_apply
        simpa only [Finset.image_image,identity,Finset.image_id] using hh
      have hiz : T.length (S.image g) = 0 := by
        apply le_antisymm _ (T.nonnegative _)
        exact le_of_not_gt (fun hp => hi (hsupport _ hp))
      rw [hz,hiz]

/-- Full statement of the invariant-risk theorem: support and level lengths. -/
theorem invariant_risk_classification (bs : List ℕ) (F : CladeTree (Leaves bs) → ℝ)
    (m : CladeTree (Leaves bs)) (hm : UniqueMin F m)
    (hF : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ T, F (relabel g T) = F T) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ d A B, AtLevel bs d A → AtLevel bs d B → m.length A = m.length B) := by
  exact (fixed_tree_iff_levels bs m).mp (invariant_risk_fixed bs F m hm hF)

/-- Full finite-sample result, including the equal-length conclusion. -/
theorem finite_mean_classification (bs : List ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (w : I → ℝ) (sample : I → CladeTree (Leaves bs))
    (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∑ i, w i * d T (sample i) ^ 2) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∃ p : Equiv.Perm I, (∀ i, w (p i) = w i) ∧
        (∀ i, sample (p i) = relabel g (sample i)))
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ k A B, AtLevel bs k A → AtLevel bs k B → m.length A = m.length B) := by
  apply invariant_risk_classification bs _ m hm
  intro g hg T
  obtain ⟨p,hw,hs⟩ := hsym g hg
  exact finite_risk_invariant d w sample g p hw hs (hiso g hg) T

/-- Full population statement with explicit measure and metric interfaces. -/
theorem population_mean_classification (bs : List ℕ)
    [MeasurableSpace (CladeTree (Leaves bs))]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (μ : MeasureTheory.Measure (CladeTree (Leaves bs))) (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∫ Y, d T Y ^ 2 ∂μ) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      MeasurableEmbedding (relabel g) ∧ MeasureTheory.MeasurePreserving (relabel g) μ μ)
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ k A B, AtLevel bs k A → AtLevel bs k B → m.length A = m.length B) := by
  apply invariant_risk_classification bs _ m hm
  intro g hg T
  exact law_risk_invariant d μ g (hsym g hg).1 (hsym g hg).2 (hiso g hg) T

end SymmetricMean
