import SparsePuzzling.Defs

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory

namespace SparsePuzzling

/-- Arm-count descent using the shared edge in the opposite directions. -/
theorem balanced_pivot_from_counts {V : Type} [DecidableEq V]
    (pivots : Finset V) (nonempty : pivots.Nonempty)
    (arms : V → Finset V) (count : V → V → ℕ) (total : ℕ)
    (partition : ∀ p ∈ pivots, ∑ u ∈ arms p, count p u = total)
    (move : ∀ p ∈ pivots, ∀ u ∈ arms p, (total+1)/2 < count p u →
      u ∈ pivots ∧ p ∈ arms u ∧ count p u + count u p = total+1) :
    ∃ p ∈ pivots, ∀ u ∈ arms p, count p u ≤ (total+1)/2 := by
  let score : V → ℕ := fun p => (arms p).sup (count p)
  obtain ⟨p, hp, minimal⟩ := Finset.exists_min_image pivots score nonempty
  refine ⟨p, hp, fun u hu => ?_⟩
  by_contra! huge
  obtain ⟨hu', hp', reverse⟩ := move p hp u hu huge
  have hsum := (Finset.sum_erase_add (arms u) (count u) hp').trans (partition u hu')
  have upper : score u ≤ count p u - 1 := by
    apply Finset.sup_le
    intro v hv
    by_cases same : v = p
    · subst v
      omega
    · have small : count u v ≤ ∑ w ∈ (arms u).erase p, count u w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨same, hv⟩)
      omega
  have hle : count p u ≤ score p := Finset.le_sup hu
  have hmin := minimal u hu'
  omega

private theorem consecutive_map {V W : Type} (f : V → W) (R : V → V → Prop)
    (S : W → W → Prop) (h : ∀ a b, R a b → S (f a) (f b)) (path : List V)
    (hp : consecutive R path) : consecutive S (path.map f) := by
  induction path with
  | nil => exact trivial
  | cons a tail ih =>
    cases tail with
    | nil => exact trivial
    | cons b tail =>
      exact ⟨h a b hp.1, ih hp.2⟩

/-- Expanding an attachment edge preserves a quartet witnessed by disjoint paths. -/
theorem attachment_quartet_from_paths {V : Type} [DecidableEq V] (g : SimpleGraph V)
    (e : Edge V) (endpoint a b c : V) (he : endpoint ∈ e) (left right : List V)
    (hleft : pathBetween (fun v w => g.Adj v w ∧ e ≠ {v,w}) endpoint a left)
    (hright : pathBetween (fun v w => g.Adj v w ∧ e ≠ {v,w}) b c right)
    (disjoint : List.Disjoint left right) :
    displayed (attachedAdj g e) (.inr false) (.inl a) (.inl b) (.inl c) := by
  let lift := Sum.inl (β := Bool) (α := V)
  have inj : Function.Injective lift := Sum.inl_injective
  have hmap (path : List V) (hp : consecutive (fun v w => g.Adj v w ∧ e ≠ {v,w}) path) :
      consecutive (attachedAdj g e) (path.map lift) :=
    consecutive_map lift _ _ (fun _ _ h => h) path hp
  have oldDisjoint := List.Disjoint.map inj disjoint
  have noFresh (flag : Bool) (path : List V) : (.inr flag : Extended V) ∉ path.map lift := by
    intro hit
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hit
    cases hv
  refine ⟨.inr false :: .inr true :: left.map lift, right.map lift, ?_, ?_, ?_⟩
  · rcases hleft with ⟨first,last,nodup,adjacent⟩
    cases left with
    | nil => simp at first
    | cons v tail =>
      simp only [List.head?_cons, Option.some.injEq] at first
      subst v
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.getLast?_cons_cons, List.getLast?_cons_cons, ← List.map_cons,
          List.getLast?_map, last]
        rfl
      · apply List.nodup_cons.mpr
        refine ⟨?_, List.nodup_cons.mpr ⟨noFresh _ _, List.Nodup.map inj nodup⟩⟩
        simp [noFresh]
      · exact ⟨Bool.false_ne_true, ⟨⟨rfl, he⟩, hmap _ adjacent⟩⟩
  · obtain ⟨first,last,nodup,adjacent⟩ := hright
    refine ⟨?_, ?_, List.Nodup.map inj nodup, hmap _ adjacent⟩
    · rw [List.head?_map, first]
      rfl
    · rw [List.getLast?_map, last]
      rfl
  · exact List.disjoint_cons_left.mpr ⟨noFresh _ _, List.disjoint_cons_left.mpr
      ⟨noFresh _ _, oldDisjoint⟩⟩

/-- Theorem 1, the exact number of halvings needed for a single insertion. -/
theorem logarithmic_insertion (count : ℕ) (positive : 0 < count) (remaining : ℕ → ℕ)
    (start : remaining 0 = count) (rounds : ℕ)
    (steps : ∀ r < rounds, 1 < remaining r ∧ remaining (r + 1) ≤ (remaining r + 1) / 2) :
    rounds ≤ ceilLogTwo count := by
  have aux : ∀ r ≤ rounds, remaining r - 1 ≤ (count-1) / 2^r := by
    intro r hr
    induction r with
    | zero => simp [start]
    | succ r ih =>
      have h := (steps r (by omega)).2
      have shift : (remaining r + 1)/2 - 1 = (remaining r - 1)/2 := by omega
      calc
        remaining (r+1)-1 ≤ ((remaining r+1)/2)-1 := Nat.sub_le_sub_right h 1
        _ = (remaining r-1)/2 := shift
        _ ≤ ((count-1)/2^r)/2 := Nat.div_le_div_right (ih (by omega))
        _ = (count-1)/2^(r+1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  cases rounds with
  | zero => omega
  | succ r =>
    have hl := (steps r (by omega)).1
    have hu := aux r (by omega)
    have countLarge : 1 < count := by
      by_contra! small
      simp [show count-1=0 by omega] at hu
      omega
    have hpow : 2^r ≤ count-1 := by
      have hdiv : 1 ≤ (count-1)/2^r := by omega
      simpa using (Nat.le_div_iff_mul_le (by positivity)).mp hdiv
    have hr := (Nat.le_log2 (show count-1 ≠ 0 by omega)).mpr hpow
    simp only [ceilLogTwo, ite_eq_right (show ¬count ≤ 1 by omega)]
    omega

/-- Summing the per-insertion bounds gives the total number of queries. -/
theorem total_query_bound (taxa : ℕ) (rounds : ℕ → ℕ) (remaining : ℕ → ℕ → ℕ)
    (start : ∀ k ∈ Finset.Ico 3 taxa, remaining k 0 = 2*k-3)
    (steps : ∀ k ∈ Finset.Ico 3 taxa, ∀ r < rounds k,
      1 < remaining k r ∧ remaining k (r+1) ≤ (remaining k r+1)/2) :
    ∑ k ∈ Finset.Ico 3 taxa, rounds k ≤ queryBound taxa := by
  apply Finset.sum_le_sum
  intro k hk
  have hk' := (Finset.mem_Ico.mp hk).1
  exact logarithmic_insertion (2*k-3) (by omega) (remaining k) (start k hk) (rounds k) (steps k hk)

/-- Theorems 1–2, agreement on the fixed path implies agreement of adaptive outputs. -/
theorem fixed_query_certificate {S Q R : Type} (query : S → Q) (next : S → R → S)
    (truth observed : Q → R) (seed : S) (n : ℕ)
    (agreement : ∀ i < n, observed (query (run query next truth seed i)) =
      truth (query (run query next truth seed i))) :
    run query next observed seed n = run query next truth seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i hi => agreement i (by omega))
    simp only [run]
    rw [h, agreement n (by omega)]

private theorem one_locus_mgf {A : Type} [Fintype A] (mass : A → ℝ)
    (nonneg : ∀ a, 0 ≤ mass a) (total : ∑ a, mass a = 1)
    (diff : A → ℝ) (range : ∀ a, -1 ≤ diff a ∧ diff a ≤ 1) (t : ℝ) :
    ∑ a, mass a * Real.exp (t * diff a) ≤
      Real.exp (t * (∑ a, mass a * diff a) + t^2 / 2) := by
  classical
  let : MeasurableSpace A := ⊤
  let : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩
  let prob : PMF A := PMF.ofFintype (fun a => ENNReal.ofReal (mass a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => nonneg a), total, ENNReal.ofReal_one])
  let : IsProbabilityMeasure prob.toMeasure := PMF.toMeasure.isProbabilityMeasure prob
  have pmf_integral (f : A → ℝ) :
      (∫ a, f a ∂prob.toMeasure) = ∑ a, mass a * f a := by
    rw [PMF.integral_eq_sum]
    simp [prob, ENNReal.toReal_ofReal, nonneg, smul_eq_mul]
  let mu := ∑ a, mass a * diff a
  have subG := hasSubgaussianMGF_of_mem_Icc (μ := prob.toMeasure)
    (X := diff) (a := -1) (b := 1) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall range)
  have subG' : HasSubgaussianMGF (fun a => diff a - mu) 1 prob.toMeasure := by
    rw [pmf_integral] at subG
    convert subG using 2
    norm_num
  have h := subG'.mgf_le t
  unfold ProbabilityTheory.mgf at h
  rw [pmf_integral] at h
  simp only [NNReal.coe_one, one_mul] at h
  have factor : ∑ a, mass a * Real.exp (t * diff a) =
      Real.exp (t*mu) * ∑ a, mass a * Real.exp (t*(diff a-mu)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [factor]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm

private theorem finite_hoeffding {A : Type} [Fintype A] (m : ℕ)
    (marginal : Fin m → A → ℝ) (nonneg : ∀ l a, 0 ≤ marginal l a)
    (total : ∀ l, ∑ a, marginal l a = 1) (delta : ℝ) (margin : 0 < delta)
    (diff : Fin m → A → ℝ) (range : ∀ l a, -1 ≤ diff l a ∧ diff l a ≤ 1)
    (means : (m : ℝ) * delta ≤ ∑ l, ∑ a, marginal l a * diff l a) :
    productProbability marginal (fun x => ∑ l, diff l (x l) ≤ 0) ≤
      Real.exp (-(m : ℝ)*delta^2/2) := by
  classical
  let mu := fun l => ∑ a, marginal l a * diff l a
  calc
    _ ≤ ∑ x : Fin m → A, ∏ l, marginal l (x l) * Real.exp (-delta * diff l (x l)) := by
      unfold productProbability
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      have nonnegMass : 0 ≤ ∏ l, marginal l (x l) := Finset.prod_nonneg (fun l _ => nonneg l (x l))
      split_ifs with hx
      · have nonnegExp : 0 ≤ -delta * ∑ l, diff l (x l) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) hx
        exact le_mul_of_one_le_right nonnegMass (Real.one_le_exp_iff.mpr nonnegExp)
      · exact mul_nonneg nonnegMass (Real.exp_pos _).le
    _ = ∏ l, ∑ a, marginal l a * Real.exp (-delta * diff l a) := by
      symm
      exact Fintype.prod_sum (κ := fun _ : Fin m => A)
        (fun l a => marginal l a * Real.exp (-delta * diff l a))
    _ ≤ ∏ l, Real.exp (-delta * mu l + delta^2/2) := by
      apply Finset.prod_le_prod₀
      · exact fun l _ => Finset.sum_nonneg (fun a _ =>
          mul_nonneg (nonneg l a) (Real.exp_pos _).le)
      · intro l _
        have h := one_locus_mgf (marginal l) (nonneg l) (total l) (diff l) (range l) (-delta)
        simpa only [neg_sq, mu] using h
    _ = Real.exp (-(delta * ∑ l, mu l) + m * (delta^2/2)) := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, nsmul_eq_mul, neg_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left means margin.le
      change delta * ((m : ℝ) * delta) ≤ delta * ∑ l, mu l at h
      nlinarith

/-- Theorem 2, finite independent loci and arbitrary dependence among quartet comparisons. -/
theorem multilocus_recovery {A : Type} [Fintype A] (m q : ℕ) (_positive : 0 < m)
    (marginal : Fin m → A → ℝ) (nonneg : ∀ l a, 0 ≤ marginal l a)
    (mass : ∀ l, ∑ a, marginal l a = 1) (delta : ℝ) (margin : 0 < delta)
    (diff : Fin q → Bool → Fin m → A → ℝ)
    (range : ∀ i alt l a, -1 ≤ diff i alt l a ∧ diff i alt l a ≤ 1)
    (means : ∀ i alt, (m : ℝ) * delta ≤ ∑ l, ∑ a, marginal l a * diff i alt l a)
    (fail : (Fin m → A) → Prop)
    (witness : ∀ x, fail x → ∃ i alt, ∑ l, diff i alt l (x l) ≤ 0) :
    productProbability marginal fail ≤ 2 * q * Real.exp (-(m : ℝ) * delta ^ 2 / 2) := by
  classical
  let bad := fun (i : Fin q × Bool) (x : Fin m → A) => ∑ l, diff i.1 i.2 l (x l) ≤ 0
  calc
    _ ≤ ∑ i : Fin q × Bool, productProbability marginal (bad i) := by
      unfold productProbability
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      have nonnegMass : 0 ≤ ∏ l, marginal l (x l) :=
        Finset.prod_nonneg (fun l _ => nonneg l (x l))
      have nonnegTerm (i : Fin q × Bool) :
          0 ≤ if bad i x then ∏ l, marginal l (x l) else 0 := by
        split_ifs
        · exact nonnegMass
        · exact le_rfl
      by_cases hx : fail x
      · obtain ⟨i, alt, h⟩ := witness x hx
        have hi : bad (i,alt) x := h
        rw [ite_eq_left hx]
        calc
          _ = (if bad (i,alt) x then ∏ l, marginal l (x l) else 0) := (ite_eq_left hi).symm
          _ ≤ _ := Finset.single_le_sum (fun i _ => nonnegTerm i) (Finset.mem_univ (i,alt))
      · rw [ite_eq_right hx]
        exact Finset.sum_nonneg (fun i _ => nonnegTerm i)
    _ ≤ ∑ _ : Fin q × Bool, Real.exp (-(m : ℝ)*delta^2/2) := by
      apply Finset.sum_le_sum
      exact fun i _ => finite_hoeffding m marginal nonneg mass delta margin
        (diff i.1 i.2) (range i.1 i.2) (means i.1 i.2)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Theorem 2 corollary, vote margin is stable under arbitrary topology prediction errors. -/
theorem margin_under_error {A : Type} [Fintype A] (mass : A → ℝ) (nonneg : ∀ x, 0 ≤ mass x)
    (actual predicted : A → Fin 3) (trueSplit alternative : Fin 3) (epsilon : ℝ)
    (bounded : (∑ x, if actual x ≠ predicted x then mass x else 0) ≤ epsilon) :
    voteMargin mass actual trueSplit alternative - 2 * epsilon ≤
      voteMargin mass predicted trueSplit alternative := by
  classical
  have bounds (u : Fin 3) : -1 ≤ difference trueSplit alternative u ∧
      difference trueSplit alternative u ≤ 1 := by
    unfold difference
    split_ifs <;> norm_num
  have he (x : A) : mass x * difference trueSplit alternative (actual x) ≤
      mass x * difference trueSplit alternative (predicted x) +
        2 * (if actual x ≠ predicted x then mass x else 0) := by
    by_cases h : actual x = predicted x
    · simp [h]
    · rw [ite_eq_left h]
      have hdelta : difference trueSplit alternative (actual x) ≤
          difference trueSplit alternative (predicted x) + 2 := by
        linarith [(bounds (actual x)).2, (bounds (predicted x)).1]
      calc
        _ ≤ mass x * (difference trueSplit alternative (predicted x)+2) :=
          mul_le_mul_of_nonneg_left hdelta (nonneg x)
        _ = _ := by ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold voteMargin
  linarith

end SparsePuzzling
