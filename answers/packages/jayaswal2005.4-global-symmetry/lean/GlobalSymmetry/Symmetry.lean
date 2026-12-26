import GlobalSymmetry.Defs

noncomputable section

open scoped Classical

namespace GlobalSymmetry
open scoped BigOperators

variable {A V E H L : Type} [Fintype A] [Fintype V] [Fintype E]

lemma asymmetry_nonneg (Q : A → A → ℚ) : 0 ≤ asymmetry Q := by
  apply Finset.sum_nonneg
  intro i hi
  exact Finset.sum_nonneg (fun j hj => sq_nonneg _)

theorem asymmetry_zero_iff (Q : A → A → ℚ) : asymmetry Q = 0 ↔ symmetric Q := by
  constructor
  · intro h i j
    have h1 : (Q i j - Q j i)^2 ≤ ∑ b, (Q i b - Q b i)^2 :=
      Finset.single_le_sum (f := fun b => (Q i b - Q b i)^2) (fun b hb => sq_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ b, (Q i b - Q b i)^2) ≤ asymmetry Q := by
      apply Finset.single_le_sum (f := fun a => ∑ b, (Q a b - Q b a)^2) (a := i)
      · intro a ha
        exact Finset.sum_nonneg (fun b hb => sq_nonneg _)
      · exact Finset.mem_univ i
    have hs : (Q i j - Q j i)^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h
    unfold asymmetry
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [h i j]
    ring

theorem simultaneous_symmetry_iff (ends : E → V × V) (Q : E → A → A → ℚ)
    (g : V → Equiv.Perm A) : edgeEnergy ends Q g = 0 ↔
      ∀ e, symmetric (relabel (Q e) (g (ends e).1) (g (ends e).2)) := by
  constructor
  · intro hz e
    apply (asymmetry_zero_iff _).mp
    have hle : asymmetry (relabel (Q e) (g (ends e).1) (g (ends e).2)) ≤
        edgeEnergy ends Q g :=
      Finset.single_le_sum (fun i hi => asymmetry_nonneg _) (Finset.mem_univ e)
    exact le_antisymm (by linarith) (asymmetry_nonneg _)
  · intro h
    unfold edgeEnergy
    exact Finset.sum_eq_zero (fun e he => (asymmetry_zero_iff _).mpr (h e))

/-- Exact transformation rule for arbitrary joint edge matrices. -/
theorem orbit_energy (ends : E → V × V) (Q : E → A → A → ℚ)
    (h g : V → Equiv.Perm A) :
    edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g =
    edgeEnergy ends Q (fun v => (g v).trans (h v)) := by
  rfl

/-- Existence of a leaf-anchored symmetric representative is invariant under
all independent relabellings of the hidden states. -/
theorem orbit_feasibility (ends : E → V × V) (Q : E → A → A → ℚ)
    (observed : Set V) (h : V → Equiv.Perm A) (hh : admissible observed h) :
    (∃ g, admissible observed g ∧ edgeEnergy ends Q g = 0) ↔
    (∃ g, admissible observed g ∧ edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g = 0) := by
  constructor
  · rintro ⟨g, hg, hz⟩
    refine ⟨fun v => (g v).trans (h v).symm, ?_, ?_⟩
    · intro v hv
      dsimp only
      rw [hg v hv, hh v hv]
      rfl
    · rw [orbit_energy]
      have hinv : (fun v => ((g v).trans (h v).symm).trans (h v)) = g := by
        funext v
        ext i
        simp
      rwa [hinv]
  · rintro ⟨g, hg, hz⟩
    refine ⟨fun v => (g v).trans (h v), ?_, ?_⟩
    · intro v hv
      dsimp only
      rw [hg v hv, hh v hv]
      rfl
    · simpa only [orbit_energy] using hz

/-- The marginal observation law itself is unchanged, not merely a likelihood
value at one dataset. Apply this to the product-form tree joint law. -/
theorem hidden_marginal_invariant [Fintype H]
    (W : L → (H → A) → ℚ) (g : H → Equiv.Perm A) (l : L) :
    (∑ x : H → A, W l (hiddenEquiv g x)) = ∑ x : H → A, W l x := by
  exact Fintype.sum_equiv (hiddenEquiv g) _ _ (fun x => rfl)



/-- Equality of the complete attainable-score sets also proves invariance of
any finite minimum, not only invariance of zero feasibility. -/
theorem orbit_scores (ends : E → V × V) (Q : E → A → A → ℚ)
    (observed : Set V) (h : V → Equiv.Perm A) (hh : admissible observed h) :
    {c : ℚ | ∃ g, admissible observed g ∧ edgeEnergy ends Q g = c} =
    {c : ℚ | ∃ g, admissible observed g ∧ edgeEnergy ends
      (fun e => relabel (Q e) (h (ends e).1) (h (ends e).2)) g = c} := by
  ext c
  constructor
  · rintro ⟨g, hg, hz⟩
    refine ⟨fun v => (g v).trans (h v).symm, ?_, ?_⟩
    · intro v hv
      dsimp only
      rw [hg v hv, hh v hv]
      rfl
    · rw [orbit_energy]
      have hinv : (fun v => ((g v).trans (h v).symm).trans (h v)) = g := by
        funext v
        ext i
        simp
      rwa [hinv]
  · rintro ⟨g, hg, hz⟩
    refine ⟨fun v => (g v).trans (h v), ?_, ?_⟩
    · intro v hv
      dsimp only
      rw [hg v hv, hh v hv]
      rfl
    · simpa only [orbit_energy] using hz

omit [Fintype V] in
/-- Product-form general Markov law written directly in compatible joint
edge matrices: each oriented edge contributes Q(parent,child)/pi(parent). -/
theorem joint_weight_relabel (root : V) (ends : E → V × V)
    (pi : V → A → ℚ) (Q : E → A → A → ℚ)
    (g : V → Equiv.Perm A) (x : V → A) :
    jointWeight root ends (fun v i => pi v (g v i))
      (fun e => relabel (Q e) (g (ends e).1) (g (ends e).2)) x =
    jointWeight root ends pi Q (fun v => g v (x v)) := by
  rfl

/-- Hidden-gauge invariance instantiated for the literal tree-product law. -/
theorem tree_leaf_law_invariant [Fintype H]
    (root : L ⊕ H) (ends : E → (L ⊕ H) × (L ⊕ H))
    (pi : (L ⊕ H) → A → ℚ) (Q : E → A → A → ℚ)
    (g : (L ⊕ H) → Equiv.Perm A)
    (fixed : ∀ l, g (Sum.inl l) = Equiv.refl A) (ell : L → A) :
    leafLaw root ends (fun v i => pi v (g v i))
      (fun e => relabel (Q e) (g (ends e).1) (g (ends e).2)) ell =
    leafLaw root ends pi Q ell := by
  unfold leafLaw
  calc
    (∑ x : H → A, jointWeight root ends (fun v i => pi v (g v i))
        (fun e => relabel (Q e) (g (ends e).1) (g (ends e).2)) (Sum.elim ell x)) =
      ∑ x : H → A, jointWeight root ends pi Q
        (Sum.elim ell (hiddenEquiv (fun h => g (Sum.inr h)) x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [joint_weight_relabel]
      congr 1
      funext v
      cases v with
      | inl l => simp [fixed]
      | inr h => rfl
    _ = ∑ x : H → A, jointWeight root ends pi Q (Sum.elim ell x) :=
      Fintype.sum_equiv (hiddenEquiv (fun h => g (Sum.inr h))) _ _ (fun x => rfl)

/-- Symmetry forces the permuted endpoint marginals to coincide. -/
theorem symmetric_endpoint_marginals (Q : A → A → ℚ)
    (s t : Equiv.Perm A) (hs : symmetric (relabel Q s t)) (i : A) :
    (∑ j, Q (s i) j) = ∑ j, Q j (t i) := by
  calc
    (∑ j, Q (s i) j) = ∑ j, Q (s i) (t j) :=
      (Fintype.sum_equiv t _ _ (fun j => rfl)).symm
    _ = ∑ j, Q (s j) (t i) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hs i j
    _ = ∑ j, Q j (t i) := Fintype.sum_equiv s _ _ (fun j => rfl)

/-- Connectedness propagates the common marginal vector from an observed
anchor. The relation may be adjacency of any connected graph. -/
theorem anchor_transport (R : V → V → Prop) (anchor : V)
    (connected : ∀ v, Relation.ReflTransGen R anchor v)
    (pi : V → A → ℚ) (g : V → Equiv.Perm A)
    (fixed : g anchor = Equiv.refl A)
    (step : ∀ u v, R u v → ∀ i, pi u (g u i) = pi v (g v i)) :
    align pi anchor g := by
  intro v i
  have eqv : pi anchor (g anchor i) = pi v (g v i) := by
    induction connected v with
    | refl => rfl
    | @tail b c path hbc ih => exact ih.trans (step b c hbc i)
  simpa only [fixed, Equiv.refl_apply] using eqv.symm

/-- Distinct node-marginal entries remove all latent-label ambiguity. This
supplies the complete uniqueness criterion used by the fast-path algorithm. -/
theorem anchored_alignment_unique (pi : V → A → ℚ) (anchor : V)
    (injective : ∀ v, Function.Injective (pi v))
    (g h : V → Equiv.Perm A) (hg : align pi anchor g) (hh : align pi anchor h) : g = h := by
  funext v
  apply Equiv.ext
  intro i
  exact injective v ((hg v i).trans (hh v i).symm)

/-- If a single candidate aligns all injective marginals, a symmetric
representative exists exactly when that candidate passes all edge tests. -/
theorem anchored_symmetry_criterion (pi : V → A → ℚ) (anchor : V)
    (injective : ∀ v, Function.Injective (pi v)) (candidate : V → Equiv.Perm A)
    (hc : align pi anchor candidate) (P : (V → Equiv.Perm A) → Prop) :
    (∃ g, align pi anchor g ∧ P g) ↔ P candidate := by
  constructor
  · rintro ⟨g, hg, hp⟩
    have hgc := anchored_alignment_unique pi anchor injective g candidate hg hc
    simpa only [hgc] using hp
  · intro hp
    exact ⟨candidate, hc, hp⟩


/-- The connected-graph bridge uses actual joint edge matrices and their
consistent endpoint marginals. No aligned-gauge premise is assumed. -/
theorem symmetry_forces_alignment (R : V → V → Prop) (anchor : V)
    (connected : ∀ v, Relation.ReflTransGen R anchor v)
    (Q : V → V → A → A → ℚ) (pi : V → A → ℚ)
    (rows : ∀ u v, R u v → ∀ i, (∑ j, Q u v i j) = pi u i)
    (cols : ∀ u v, R u v → ∀ j, (∑ i, Q u v i j) = pi v j)
    (g : V → Equiv.Perm A) (fixed : g anchor = Equiv.refl A)
    (hs : ∀ u v, R u v → symmetric (relabel (Q u v) (g u) (g v))) :
    align pi anchor g := by
  apply anchor_transport R anchor connected pi g fixed
  intro u v huv i
  have h := symmetric_endpoint_marginals (Q u v) (g u) (g v) (hs u v huv) i
  rw [rows u v huv (g u i), cols u v huv (g v i)] at h
  exact h

/-- Complete leaf-anchored criterion for injective node marginals. The
candidate is constructed by matching marginal values, then tested on edges. -/
theorem distinct_marginal_criterion (R : V → V → Prop) (anchor : V)
    (connected : ∀ v, Relation.ReflTransGen R anchor v)
    (Q : V → V → A → A → ℚ) (pi : V → A → ℚ)
    (rows : ∀ u v, R u v → ∀ i, (∑ j, Q u v i j) = pi u i)
    (cols : ∀ u v, R u v → ∀ j, (∑ i, Q u v i j) = pi v j)
    (injective : ∀ v, Function.Injective (pi v))
    (observed : Set V) (ha : anchor ∈ observed)
    (candidate : V → Equiv.Perm A) (hc : align pi anchor candidate) :
    (∃ g, admissible observed g ∧
      ∀ u v, R u v → symmetric (relabel (Q u v) (g u) (g v))) ↔
    (admissible observed candidate ∧
      ∀ u v, R u v → symmetric (relabel (Q u v) (candidate u) (candidate v))) := by
  constructor
  · rintro ⟨g, hg, hs⟩
    have halign := symmetry_forces_alignment R anchor connected Q pi rows cols g (hg anchor ha) hs
    have heq := anchored_alignment_unique pi anchor injective g candidate halign hc
    simpa only [heq] using And.intro hg hs
  · intro hcand
    exact ⟨candidate, hcand.1, hcand.2⟩

end GlobalSymmetry
