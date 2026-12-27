module

public import SingletCodon.Defs

@[expose] public section

open scoped BigOperators
namespace SingletCodon

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem codon_generator_balance {L : Type*} [DecidableEq L]
    (pi : Triplet A → ℝ) (exchange : Triplet A → Triplet A → ℝ)
    (label : Triplet A → L) (omega : ℝ)
    (hsym : ∀ x y, exchange x y = exchange y x) (x y : Triplet A) :
    pi x * generator pi exchange label omega x y =
      pi y * generator pi exchange label omega y x := by
  classical
  by_cases h : x = y
  · subst y
    rfl
  unfold generator exchangeRate
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  have hpositions : (Finset.univ.filter fun i => x i ≠ y i) =
      (Finset.univ.filter fun i => y i ≠ x i) := by
    ext i
    simp [ne_comm]
  rw [hpositions,hsym x y]
  by_cases hl : label x = label y
  · simp only [hl,ite_true]
    split <;> ring
  · rw [ite_eq_right hl,ite_eq_right (Ne.symm hl)]
    split <;> ring

private theorem indicator_nonneg (a : Prop) : 0 ≤ indicator a := by
  unfold indicator
  split <;> norm_num

omit [DecidableEq A] in
private theorem joint_nonneg {n : ℕ} {P : Type*} [Fintype P]
    (s : Pattern n P) (pi : Triplet A → ℝ)
    (k : P → Triplet A → Triplet A → ℝ) (h : Fin n → Fin 3 → A → ℝ)
    (hpi : Probability pi) (hk : ∀ p, Stochastic (k p))
    (hh : ∀ t i, Probability (h t i)) (x : Fin n → Triplet A) (z : P → Triplet A) :
    0 ≤ jointWeight s pi k h x z := by
  unfold jointWeight
  apply mul_nonneg _ (Finset.prod_nonneg fun p _ => (hk p (x (s.source p))).1 (z p))
  apply Finset.prod_nonneg
  intro t _
  split
  · exact hpi.1 _
  · apply Finset.prod_nonneg
    intro i _
    unfold positionFactor
    split
    · exact (hh t i).1 _
    · exact indicator_nonneg _

private theorem equality_indicator_sum {T : Type*} [Fintype T] (a : T) :
    ∑ b : T, indicator (a = b) = 1 := by
  classical
  unfold indicator
  simp [Finset.sum_ite_eq]

omit [DecidableEq A] in
theorem condition_on_supported_triplets {n : ℕ} {P O : Type*}
    [Fintype P] [DecidableEq P] [Fintype O] [DecidableEq O] (s : Pattern n P) (pi : Triplet A → ℝ)
    (k : P → Triplet A → Triplet A → ℝ) (h : Fin n → Fin 3 → A → ℝ)
    (keep : (Fin n → Triplet A) → Prop) (read : O → Fin n × Fin 3)
    (hpi : Probability pi) (hk : ∀ p, Stochastic (k p))
    (hh : ∀ t i, Probability (h t i))
    (hpositive : 0 < supportMass s pi k h keep) :
    Probability (fun y => observedMass s pi k h keep read y /
      supportMass s pi k h keep) := by
  classical
  constructor
  · intro y
    apply div_nonneg _ hpositive.le
    unfold observedMass
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (joint_nonneg s pi k h hpi hk hh x z) (indicator_nonneg _))
        (indicator_nonneg _)
  · rw [← Finset.sum_div]
    have hsum : ∑ y : O → A, observedMass s pi k h keep read y =
        supportMass s pi k h keep := by
      unfold observedMass supportMass
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum, equality_indicator_sum,mul_one]
    rw [hsum,div_self hpositive.ne']

theorem gap_free_transmission (k : Triplet A → Triplet A → ℝ)
    (x y : Triplet A) :
    transmission k x y Finset.univ = k x y := by
  classical
  unfold transmission
  calc
    _ = ∑ z, if z = y then k x z else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases he : z = y
      · subst z
        simp [indicator]
      · have hne : ∃ i, z i ≠ y i := by
          by_contra! h
          exact he (funext h)
        obtain ⟨i,hi⟩ := hne
        have hz : (∏ i : Fin 3, indicator (z i = y i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator,hi])
        simp [hz, he]
    _ = k x y := by simp [Finset.sum_ite_eq']

omit [DecidableEq A] in
theorem no_transmission (k : Triplet A → Triplet A → ℝ)
    (hk : Stochastic k) (x y : Triplet A) :
    transmission k x y ∅ = 1 := by
  simpa [transmission] using (hk x).2

/-- Scan step with earlier variables H, variables E closing at this column,
and values r for the retained variables. G depends only on the current column. -/
theorem frontier_step_exact {H E R C : Type*} [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]
    [Fintype C] (F : (H → C) → (E → C) → R → ℝ) (G : (E → C) → R → ℝ)
    (r : R) :
    (∑ e : E → C, (∑ p : H → C, F p e r) * G e r) =
    ∑ q : (H ⊕ E) → C, F (q ∘ Sum.inl) (q ∘ Sum.inr) r * G (q ∘ Sum.inr) r := by
  let eq := Equiv.sumArrowEquivProdArrow H E C
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type (fun p : (H → C) × (E → C) => F p.1 p.2 r * G p.2 r)]
  exact (Fintype.sum_equiv eq (fun q => F (q ∘ Sum.inl) (q ∘ Sum.inr) r * G (q ∘ Sum.inr) r)
    (fun p => F p.1 p.2 r * G p.2 r) (fun _ => rfl)).symm

/-- Active intervals inject into their rows or proposal edges at each column. -/
theorem active_variables_le {W V E : Type*} [Fintype V] [Fintype E]
    (active : Finset W) (rowOrEdge : {v // v ∈ active} → V ⊕ E)
    (h : Function.Injective rowOrEdge) :
    active.card ≤ Fintype.card V + Fintype.card E := by
  have hc := Fintype.card_le_of_injective rowOrEdge h
  simpa using hc

private def lastTupleEquiv {n : ℕ} (X : Fin (n+1) → Type*) :
    ((i : Fin n) → X i.castSucc) × X (Fin.last n) ≃ ((i : Fin (n+1)) → X i) where
  toFun x := Fin.snoc x.1 x.2
  invFun x := (fun i => x i.castSucc, x (Fin.last n))
  left_inv x := by simp
  right_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem sum_last {n : ℕ} {X : Fin (n+1) → Type*} [∀ i, Fintype (X i)]
    (f : ((i : Fin (n+1)) → X i) → ℝ) :
    (∑ x, f x) = ∑ p : ((i : Fin n) → X i.castSucc), ∑ a : X (Fin.last n), f (Fin.snoc p a) := by
  rw [← (lastTupleEquiv X).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- A product of normalized conditional rows has unit mass when each row uses only earlier variables. -/
theorem triangular_mass {n : ℕ} (X : Fin n → Type*) [∀ i, Fintype (X i)]
    (reference : (i : Fin n) → X i)
    (factor : (i : Fin n) → ((i : Fin n) → X i) → X i → ℝ)
    (past : ∀ i a b, (∀ j, j < i → a j = b j) → ∀ v, factor i a v = factor i b v)
    (rows : ∀ i a, ∑ v, factor i a v = 1) :
    (∑ a : (i : Fin n) → X i, ∏ i, factor i a (a i)) = 1 := by
  classical
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let X' := fun i : Fin n => X i.castSucc
    let factor' : (i : Fin n) → ((i : Fin n) → X' i) → X' i → ℝ :=
      fun i a v => factor i.castSucc (Fin.snoc a (reference (Fin.last n))) v
    have past' (i : Fin n) (a b : (i : Fin n) → X' i)
        (he : ∀ j, j < i → a j = b j) (v : X' i) : factor' i a v = factor' i b v := by
      apply past i.castSucc
      intro j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · intro hr
        exact (not_lt_of_ge (Fin.le_last _) hr).elim
      · intro hr
        simpa only [Fin.snoc_castSucc] using he t (by simpa using hr)
    have row' (i : Fin n) (a : (i : Fin n) → X' i) : ∑ v, factor' i a v = 1 :=
      rows i.castSucc _
    have hstep (a : (i : Fin n) → X' i) (v : X (Fin.last n)) :
        (∏ i, factor i (Fin.snoc a v) (Fin.snoc a v i)) =
          (∏ i, factor' i a (a i)) * factor (Fin.last n) (Fin.snoc a (reference (Fin.last n))) v := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        apply past i.castSucc
        intro j
        refine Fin.lastCases ?_ (fun t => ?_) j
        · intro hr
          exact (not_lt_of_ge (Fin.le_last _) hr).elim
        · intro _
          simp only [Fin.snoc_castSucc]
      · apply past (Fin.last n)
        intro j
        refine Fin.lastCases ?_ (fun t => ?_) j
        · intro hr
          exact (lt_irrefl _ hr).elim
        · intro _
          simp only [Fin.snoc_castSucc]
    rw [sum_last]
    simp_rw [hstep,← Finset.mul_sum,rows,mul_one]
    exact ih X' (fun i => reference i.castSucc) factor' past' row'

omit [DecidableEq A] in
theorem joint_is_normalized {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (s : Pattern n P) (pi : Triplet A → ℝ)
    (k : P → Triplet A → Triplet A → ℝ) (h : Fin n → Fin 3 → A → ℝ)
    (hpi : Probability pi) (hk : ∀ p, Stochastic (k p))
    (hh : ∀ t i, Probability (h t i)) :
    Probability (fun u : (Fin n → Triplet A) × (P → Triplet A) =>
      jointWeight s pi k h u.1 u.2) := by
  classical
  let Fiber := fun i => {p : P // s.source p = i}
  let X := fun i => Triplet A × (Fiber i → Triplet A)
  let observed := fun (a : (i : Fin n) → X i) (p : P) => (a (s.source p)).2 ⟨p,rfl⟩
  let position := fun (i : Fin n) (a : (i : Fin n) → X i) (v : Triplet A) (j : Fin 3) =>
    match s.supplier i j with
    | none => h i j (v j)
    | some (p,k) => indicator (observed a p k = v j)
  let row := fun (i : Fin n) (a : (i : Fin n) → X i) (v : Triplet A) =>
    if s.root i then pi v else ∏ j, position i a v j
  let factor : (i : Fin n) → ((i : Fin n) → X i) → X i → ℝ :=
    fun i a v => row i a v.1 * ∏ p : Fiber i, k p v.1 (v.2 p)
  have hne : Nonempty (Triplet A) := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    simpa using hpi.2
  let c := Classical.choice hne
  let reference : (i : Fin n) → X i := fun _ => (c, fun _ => c)
  have hrow (i : Fin n) (a : (i : Fin n) → X i) : ∑ v, factor i a v = 1 := by
    rw [Fintype.sum_prod_type]
    change (∑ v : Triplet A, ∑ w : Fiber i → Triplet A,
      row i a v * ∏ p : Fiber i, k p v (w p)) = 1
    have hkernel (v : Triplet A) : (∑ w : Fiber i → Triplet A,
        ∏ p : Fiber i, k p v (w p)) = 1 := by
      rw [← Fintype.prod_sum]
      simp_rw [(hk _ v).2,Finset.prod_const_one]
    simp_rw [← Finset.mul_sum,hkernel,mul_one]
    by_cases hi : s.root i = true
    · simpa [row,hi] using hpi.2
    · have ff : s.root i = false := Bool.eq_false_iff.mpr hi
      simp only [row,ff,Bool.false_eq_true,ite_false]
      have hopen (j : Fin 3) : (∑ z : A, match s.supplier i j with
        | none => h i j z
        | some (p,k) => indicator (observed a p k = z)) = 1 := by
        cases hsup : s.supplier i j with
        | none => simpa [hsup] using (hh i j).2
        | some pair =>
          obtain ⟨p,k⟩ := pair
          exact equality_indicator_sum (observed a p k)
      let pos : Fin 3 → A → ℝ := fun j z => match s.supplier i j with
        | none => h i j z
        | some (p,k) => indicator (observed a p k = z)
      change (∑ v : (j : Fin 3) → A, ∏ j, pos j (v j)) = 1
      calc
        _ = ∏ j, ∑ z, pos j z :=
          (Fintype.prod_sum (κ := fun _ : Fin 3 => A) pos).symm
        _ = 1 := by simp_rw [show ∀ j, ∑ z, pos j z = 1 from hopen,Finset.prod_const_one]
  have hpast (i : Fin n) (a b : (i : Fin n) → X i)
      (he : ∀ j, j < i → a j = b j) (v : X i) : factor i a v = factor i b v := by
    change row i a v.1 * _ = row i b v.1 * _
    congr 1
    unfold row
    by_cases hi : s.root i = true
    · simp [hi]
    · have ff : s.root i = false := Bool.eq_false_iff.mpr hi
      simp only [ff,Bool.false_eq_true,ite_false]
      apply Finset.prod_congr rfl
      intro j _
      unfold position
      cases hsup : s.supplier i j with
      | none => rfl
      | some pair =>
        obtain ⟨p,k⟩ := pair
        change indicator ((a (s.source p)).2 ⟨p,rfl⟩ k = v.1 j) =
          indicator ((b (s.source p)).2 ⟨p,rfl⟩ k = v.1 j)
        rw [he _ (s.earlier i j p k hsup)]
  let pack : ((i : Fin n) → X i) ≃ (Fin n → Triplet A) × (P → Triplet A) := {
    toFun := fun a => (fun i => (a i).1, observed a)
    invFun := fun a i => (a.1 i, fun p => a.2 p)
    left_inv := by
      intro a
      funext i
      apply Prod.ext
      · rfl
      · funext p
        obtain ⟨p,he⟩ := p
        subst i
        rfl
    right_inv := by intro a; rfl }
  have grouped (a : (i : Fin n) → X i) :
      (∏ i, factor i a (a i)) = jointWeight s pi k h (pack a).1 (pack a).2 := by
    unfold factor jointWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← (Equiv.sigmaFiberEquiv s.source).prod_comp
        (fun p => k p ((pack a).1 (s.source p)) ((pack a).2 p)),Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro p _
    obtain ⟨p,he⟩ := p
    subst i
    rfl
  refine ⟨fun a => joint_nonneg s pi k h hpi hk hh a.1 a.2,?_⟩
  rw [← pack.sum_comp (fun a => jointWeight s pi k h a.1 a.2)]
  simp_rw [← grouped]
  exact triangular_mass X reference factor hpast hrow

private theorem sum_binary_triplet (f : Triplet (Fin 2) → ℝ) :
    (∑ x, f x) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) := by
  simp_rw [sum_last]
  rw [Fintype.sum_unique]
  rfl

theorem split_triplet_probability :
    (∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 0 = 0 ∧ x 2 = 0)) = 2 / 5 ∧
    (∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 0 = 0)) = 1 / 2 ∧
    (∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 2 = 0)) = 1 / 2 := by
  simp_rw [sum_binary_triplet, Fin.sum_univ_two]
  norm_num [binaryLaw, indicator, Fin.snoc]

theorem root_orientation_example :
    binaryLaw (fun _ => 0) = 1 / 5 ∧
    ((∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 0 = 0 ∧ x 1 = 0))
      * (1 / 2 : ℝ)) = 1 / 8 := by
  simp_rw [sum_binary_triplet, Fin.sum_univ_two]
  norm_num [binaryLaw, indicator, Fin.snoc]

theorem normalized_root_mixture {Root Outcome : Type*}
    [Fintype Root] [Fintype Outcome] (prior : Root → ℝ)
    (law : Root → Outcome → ℝ) (hprior : Probability prior)
    (hlaw : ∀ r, Probability (law r)) :
    Probability (fun y => ∑ r, prior r * law r y) := by
  classical
  constructor
  · intro y
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hprior.1 r) ((hlaw r).1 y)
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hlaw _).2, mul_one]
    exact hprior.2

end

end SingletCodon
