import NegativePauplin.Fidelity

/-! Complete positivity classification for maximum singleton-and-pair split systems. -/
namespace NegativePauplin
open scoped BigOperators Matrix

/-- Nonnegative pair weights make every literal generalized Pauplin coefficient nonnegative. -/
theorem finite_gamma_nonnegative {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (A : Finset V) (x : V) :
    0 ≤ finiteGamma u v w A x := by
  unfold finiteGamma
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact hw e
  · norm_num

/-- With all singleton rows present, coefficient nonnegativity is exactly pair nonnegativity. -/
theorem selected_nonnegative_iff {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) :
    selectedGammaNonnegative u v selected w ↔ ∀ e, 0 ≤ w e := by
  constructor
  · intro h e
    have hs := h.1 (u e) (v e)
    rw [finite_gamma_singleton_pair u v w hne hunique e] at hs
    linarith
  · intro h
    exact ⟨fun x y => finite_gamma_nonnegative u v w h {x} y,
      fun e _ y => finite_gamma_nonnegative u v w h {u e, v e} y⟩

/-- The degree of the half-weight selected-pair vector is half the ordinary selected degree. -/
theorem selectedHalf_degree {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (selected : Finset E) (x : V) :
    edgeDegree u v (selectedHalf selected) x = (selectedDegree u v selected x : ℝ) / 2 := by
  classical
  let K := selected.filter (fun e => u e = x ∨ v e = x)
  have hterm : ∀ e : E,
      (if u e = x ∨ v e = x then selectedHalf selected e else 0) =
        if e ∈ K then (1 / 2 : ℝ) else 0 := by
    intro e
    by_cases hm : e ∈ selected <;> by_cases hi : u e = x ∨ v e = x <;>
      simp [selectedHalf, K, hm, hi]
  unfold edgeDegree
  simp_rw [hterm]
  simp [Finset.sum_ite, K, selectedDegree, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  ext e
  simp

/-- Ordinary selected degrees sum to twice the number of selected pairs. -/
theorem selectedDegree_sum {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e) :
    (∑ x, (selectedDegree u v selected x : ℝ)) = 2 * (selected.card : ℝ) := by
  have h := sum_edgeDegree u v (selectedHalf selected) hne
  simp_rw [selectedHalf_degree] at h
  have hs : (∑ e, selectedHalf selected e) = (selected.card : ℝ) / 2 := by
    simp [selectedHalf, Finset.sum_ite, nsmul_eq_mul, div_eq_mul_inv]
  rw [hs, ← Finset.sum_div] at h
  linarith

/-- Lemma 5.1: a nonnegative unit-cut vector permits at most two chosen pairs at each vertex. -/
theorem selectedDegree_le_two {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hd : ∀ x, edgeDegree u v w x = 1)
    (hp : ∀ e ∈ selected, pairCutValue u v w e = 1)
    (hw : ∀ e, 0 ≤ w e) (x : V) :
    selectedDegree u v selected x ≤ 2 := by
  have hhalf : ∀ e ∈ selected, w e = 1 / 2 := fun e he => unit_pair_half u v w hd e (hp e he)
  have hle : edgeDegree u v (selectedHalf selected) x ≤ edgeDegree u v w x := by
    unfold edgeDegree
    apply Finset.sum_le_sum
    intro e he
    by_cases hi : u e = x ∨ v e = x
    · simp only [if_pos hi]
      by_cases hm : e ∈ selected
      · simp [selectedHalf, hm, hhalf e hm]
      · simpa [selectedHalf, hm] using hw e
    · simp [hi]
  rw [selectedHalf_degree, hd] at hle
  have hcast : (selectedDegree u v selected x : ℝ) ≤ 2 := by linarith
  exact_mod_cast hcast

/-- The local obstruction already applies when just one vertex has three selected pairs. -/
theorem local_pair_obstruction {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e, v e} = 1)
    (x : V) (hx : 3 ≤ selectedDegree u v selected x) :
    ∃ e, finiteGamma u v w {u e} (v e) < 0 := by
  classical
  have hd : ∀ y, edgeDegree u v w y = 1 := by
    intro y
    rw [← finite_singleton_degree u v w hne y]
    exact hs y
  have hpair : ∀ e ∈ selected, pairCutValue u v w e = 1 := by
    intro e he
    rw [← finite_pair_cut u v w hne hunique e]
    exact hp e he
  by_contra hn
  have hw : ∀ e, 0 ≤ w e := by
    intro e
    have h : 0 ≤ finiteGamma u v w {u e} (v e) :=
      le_of_not_gt (fun he => hn ⟨e, he⟩)
    rw [finite_gamma_singleton_pair u v w hne hunique e] at h
    linarith
  have hbound := selectedDegree_le_two u v w selected hd hpair hw x
  omega

/-- Five selected pairs on five vertices must all have degree two if no degree exceeds two. -/
theorem five_selected_degrees {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e) (hn : Fintype.card V = 5) (hq : selected.card = 5)
    (hd : ∀ x, selectedDegree u v selected x ≤ 2) :
    ∀ x, selectedDegree u v selected x = 2 := by
  have hsum := selectedDegree_sum u v selected hne
  have hnonneg : ∀ x : V, 0 ≤ 2 - (selectedDegree u v selected x : ℝ) := by
    intro x
    have hc : (selectedDegree u v selected x : ℝ) ≤ 2 := by exact_mod_cast hd x
    linarith
  have hzero : (∑ x : V, (2 - (selectedDegree u v selected x : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    norm_num [hn, hq]
  intro x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnonneg x)).mp hzero x
    (Finset.mem_univ x)
  have heq : (selectedDegree u v selected x : ℝ) = 2 := by linarith
  exact_mod_cast heq

/-- The candidate solves the literal singleton and pair equations whenever selected degrees are two. -/
theorem selectedHalf_unit_cuts {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hd : ∀ x, selectedDegree u v selected x = 2) :
    (∀ x, finiteCutValue u v (selectedHalf selected) {x} = 1) ∧
    (∀ e ∈ selected, finiteCutValue u v (selectedHalf selected) {u e, v e} = 1) := by
  have hdegree : ∀ x, edgeDegree u v (selectedHalf selected) x = 1 := by
    intro x
    rw [selectedHalf_degree, hd]
    norm_num
  constructor
  · intro x
    rw [finite_singleton_degree u v (selectedHalf selected) hne x]
    exact hdegree x
  · intro e he
    rw [finite_pair_cut u v (selectedHalf selected) hne hunique e]
    simp [pairCutValue, hdegree, selectedHalf, he]

/-- Matrix injectivity identifies the half-weight vector from its actual cut data. -/
theorem selectedHalf_unique {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hinj : Function.Injective (selectedCutValues u v selected))
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e, v e} = 1)
    (hd : ∀ x, selectedDegree u v selected x = 2) :
    w = selectedHalf selected := by
  apply hinj
  have hc := selectedHalf_unit_cuts u v selected hne hunique hd
  apply Prod.ext
  · funext x
    exact (hs x).trans (hc.1 x).symm
  · funext e
    exact (hp e.1 e.2).trans (hc.2 e.1 e.2).symm

/-- Theorem 5.2: the complete positivity criterion in the maximum singleton-and-pair class. -/
theorem maximum_pair_positivity_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hinj : Function.Injective (selectedCutValues u v selected))
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e, v e} = 1)
    (hn : 5 ≤ Fintype.card V)
    (hq : selected.card = (Fintype.card V).choose 2 - Fintype.card V) :
    selectedGammaNonnegative u v selected w ↔
      Fintype.card V = 5 ∧ (∀ x, selectedDegree u v selected x = 2) := by
  classical
  have hd : ∀ x, edgeDegree u v w x = 1 := by
    intro x
    rw [← finite_singleton_degree u v w hne x]
    exact hs x
  have hpair : ∀ e ∈ selected, pairCutValue u v w e = 1 := by
    intro e he
    rw [← finite_pair_cut u v w hne hunique e]
    exact hp e he
  constructor
  · intro h
    have hw := (selected_nonnegative_iff u v w selected hne hunique).mp h
    have hn5 : Fintype.card V = 5 := by
      by_contra hne5
      have hn6 : 6 ≤ Fintype.card V := by omega
      have hcount : Fintype.card V < selected.card := by
        rw [hq]
        exact pair_only_dense hn6
      rcases pair_density_obstruction u v w selected hne hd hpair hcount with ⟨e, he⟩
      exact (not_lt_of_ge (hw e)) he
    have hq5 : selected.card = 5 := by rw [hq, hn5]; norm_num [show Nat.choose 5 2 = 10 by decide]
    exact ⟨hn5, five_selected_degrees u v selected hne hn5 hq5
      (selectedDegree_le_two u v w selected hd hpair hw)⟩
  · rintro ⟨hn5, hdeg⟩
    rw [selectedHalf_unique u v w selected hne hunique hinj hs hp hdeg]
    apply (selected_nonnegative_iff u v (selectedHalf selected) selected hne hunique).mpr
    intro e
    unfold selectedHalf
    split_ifs <;> norm_num

/-- The row presentation uses exactly the literal separation coefficients. -/
theorem selectedMatrix_values {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (w : E → ℝ) (r : SelectedRow V selected) :
    (selectedMatrix u v selected *ᵥ w) r =
      finiteCutValue u v w (selectedSide u v selected r) := by
  simp [Matrix.mulVec, dotProduct, selectedMatrix, finiteCutValue, ite_mul]

/-- At full size, independence of the literal cut rows gives injectivity of actual cut data. -/
theorem selected_independent_injective {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hcard : Fintype.card (SelectedRow V selected) = Fintype.card E)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row) :
    Function.Injective (selectedCutValues u v selected) := by
  have hdim : Module.finrank ℝ (E → ℝ) =
      Module.finrank ℝ (SelectedRow V selected → ℝ) := by
    simpa only [Module.finrank_pi] using hcard.symm
  have hinj : Function.Injective (selectedMatrix u v selected).mulVec :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (selectedMatrix u v selected).mulVecLin)).mpr hlin.mulVec_surjective
  intro w w' h
  apply hinj
  funext r
  rw [selectedMatrix_values, selectedMatrix_values]
  rcases r with x | e
  · exact congrFun (congrArg Prod.fst h) x
  · exact congrFun (congrArg Prod.snd h) e

/-- Row independence also guarantees that a source right inverse actually exists. -/
theorem selected_right_inverse_exists {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row) :
    ∃ R : Matrix E (SelectedRow V selected) ℝ, selectedMatrix u v selected * R = 1 := by
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp hlin.mulVec_surjective

/-- Row sums of every source right inverse satisfy the actual unit-cut equations. -/
theorem selected_right_inverse_units {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (R : Matrix E (SelectedRow V selected) ℝ) (hR : selectedMatrix u v selected * R = 1) :
    (∀ x, finiteCutValue u v (R *ᵥ (fun _ => (1 : ℝ))) {x} = 1) ∧
    (∀ e ∈ selected, finiteCutValue u v (R *ᵥ (fun _ => (1 : ℝ))) {u e, v e} = 1) := by
  have hm : selectedMatrix u v selected *ᵥ (R *ᵥ (fun _ => (1 : ℝ))) =
      (fun _ => (1 : ℝ)) := by
    rw [Matrix.mulVec_mulVec, hR]
    simp
  have hrow (r : SelectedRow V selected) := congrFun hm r
  simp only [selectedMatrix_values] at hrow
  exact ⟨fun x => hrow (Sum.inl x), fun e he => hrow (Sum.inr ⟨e, he⟩)⟩

/-- The source double sum factors through the right-inverse row-sum vector. -/
theorem selected_source_factor {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (R : Matrix E (SelectedRow V selected) ℝ)
    (r : SelectedRow V selected) (x : V) :
    selectedSourceGamma u v selected R r x =
      finiteGamma u v (R *ᵥ (fun _ => (1 : ℝ))) (selectedSide u v selected r) x := by
  classical
  unfold selectedSourceGamma finiteGamma
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  by_cases hi : u e = x ∨ v e = x
  · by_cases hs : (u e ∈ selectedSide u v selected r ∧ v e ∉ selectedSide u v selected r) ∨
        (v e ∈ selectedSide u v selected r ∧ u e ∉ selectedSide u v selected r)
    · simp [hi, hs, selectedMatrix, Matrix.mulVec, dotProduct]
    · simp [hi, hs, selectedMatrix]
  · simp [hi]

/-- Nonnegativity in the literal source formula is exactly the factorized coefficient condition. -/
theorem selected_source_nonnegative_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (selected : Finset E) (R : Matrix E (SelectedRow V selected) ℝ) :
    (∀ r x, 0 ≤ selectedSourceGamma u v selected R r x) ↔
      selectedGammaNonnegative u v selected (R *ᵥ (fun _ => (1 : ℝ))) := by
  simp only [selected_source_factor]
  constructor
  · intro h
    exact ⟨fun x y => h (Sum.inl x) y, fun e he y => h (Sum.inr ⟨e, he⟩) y⟩
  · intro h r x
    rcases r with y | e
    · exact h.1 y x
    · exact h.2 e.1 e.2 x

/-- Theorem 5.2 for full independent literal split matrices and the source right-inverse formula. -/
theorem source_maximum_pair_positivity_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hlin : LinearIndependent ℝ (selectedMatrix u v selected).row)
    (hn : 5 ≤ Fintype.card V)
    (hE : Fintype.card E = (Fintype.card V).choose 2)
    (hq : selected.card = (Fintype.card V).choose 2 - Fintype.card V)
    (R : Matrix E (SelectedRow V selected) ℝ) (hR : selectedMatrix u v selected * R = 1) :
    (∀ r x, 0 ≤ selectedSourceGamma u v selected R r x) ↔
      Fintype.card V = 5 ∧ (∀ x, selectedDegree u v selected x = 2) := by
  have hnchoose : Fintype.card V ≤ (Fintype.card V).choose 2 := by
    rw [Nat.choose_two_right]
    have hsub : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel (by omega)
    have hprod : 2 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by nlinarith
    omega
  have hcard : Fintype.card (SelectedRow V selected) = Fintype.card E := by
    simp only [SelectedRow, Fintype.card_sum, Fintype.card_coe]
    rw [hq, hE]
    omega
  have hinj := selected_independent_injective u v selected hcard hlin
  have hunits := selected_right_inverse_units u v selected R hR
  rw [selected_source_nonnegative_iff]
  exact maximum_pair_positivity_iff u v _ selected hne hunique hinj hunits.1 hunits.2 hn hq

end NegativePauplin
