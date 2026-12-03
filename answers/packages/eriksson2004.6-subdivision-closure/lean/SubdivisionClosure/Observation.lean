import SubdivisionClosure.Trees

namespace SubdivisionClosure

theorem finite_uniform_positive {X : Type*} [Fintype X] (f : X → ℝ)
    (hf : ∀ x, 0 < f x) : ∃ γ : ℝ, 0 < γ ∧ ∀ x, γ ≤ f x := by
  classical
  have aux : ∀ s : Finset X, ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ s, γ ≤ f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s ha ih =>
        obtain ⟨γ, hγ, hbound⟩ := ih
        refine ⟨min γ (f a), lt_min hγ (hf a), ?_⟩
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hbound x hxs)
  obtain ⟨γ, hγ, hbound⟩ := aux Finset.univ
  exact ⟨γ, hγ, fun x => hbound x (Finset.mem_univ x)⟩

theorem nondegenerate_iff {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ) :
    Nondegenerate T M ρ ↔ ∀ e i, 0 < parentMass T M ρ e i := by
  constructor
  · rintro ⟨γ, hγ, hbound⟩ e i
    exact hγ.trans_le (hbound e i)
  · intro h
    obtain ⟨γ, hγ, hbound⟩ := finite_uniform_positive
      (fun x : Fin n × Bool => parentMass T M ρ x.1 x.2) (fun x => h x.1 x.2)
    exact ⟨γ, hγ, fun e i => hbound (e, i)⟩

/-- Summing the last child's state preserves every event on the older vertices. -/
theorem sum_extension_event {X : Type*} [Fintype X] (P : X → ℝ)
    (A : Kernel) (g : X → Bool) (S : X → Prop) [DecidablePred S] :
    (∑ h : X × Bool, if S h.1 then P h.1 * A.entry (g h.1) h.2 else 0) =
      ∑ x, if S x then P x else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hS : S x
  · simp only [hS, if_true, ← Finset.mul_sum, row_sum, mul_one]
  · simp [hS]

theorem sum_extension_pair {X : Type*} [Fintype X] (P : X → ℝ)
    (A : Kernel) (g : X → Bool) (i j : Bool) :
    (∑ h : X × Bool, if (g h.1, h.2) = (i, j) then P h.1 * A.entry (g h.1) h.2 else 0) =
      (∑ x, if g x = i then P x else 0) * A.entry i j := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hgi : g x = i
  · simp [hgi]
  · simp [Prod.mk.injEq, hgi]

/-- Literal parent-child marginals recover each stochastic conditional row. -/
theorem pairMass_formula {n : ℕ} (T : Tree n) (M : Fin n → Kernel) (ρ : Bool → ℝ) :
    ∀ e i j, pairMass T M ρ e i j = parentMass T M ρ e i * (M e).entry i j := by
  induction T with
  | root => intro e; exact Fin.elim0 e
  | @add n T p ih =>
      let P := joint T (fun f => M f.castSucc) ρ
      let A := M (Fin.last n)
      let g := fun h : History (n + 1) => state h p
      intro e
      refine Fin.lastCases ?_ (fun f => ?_) e
      · intro i j
        have hp := sum_extension_pair P A g i j
        have hm := sum_extension_event P A g (fun x => g x = i)
        simp only [pairMass, parentMass, eventMass, edgeObservation, joint, Fin.lastCases_last]
        exact hp.trans (congrArg (fun m : ℝ => m * A.entry i j) hm.symm)
      · intro i j
        have hp := sum_extension_event P A g (fun x => edgeObservation T f x = (i, j))
        have hm := sum_extension_event P A g (fun x => (edgeObservation T f x).1 = i)
        simp only [pairMass, parentMass, eventMass, edgeObservation, joint, Fin.lastCases_castSucc]
        exact hp.trans ((ih (fun f => M f.castSucc) f i j).trans
          (congrArg (fun m : ℝ => m * (M f.castSucc).entry i j) hm.symm))

theorem event_error {X : Type*} [Fintype X] (P Q : X → ℝ)
    (S : X → Prop) [DecidablePred S] :
    |(∑ x, if S x then P x else 0) - (∑ x, if S x then Q x else 0)| ≤
      2 * totalVariation P Q := by
  rw [← Finset.sum_sub_distrib]
  have hb : |∑ x, ((if S x then P x else 0) - (if S x then Q x else 0))| ≤
      ∑ x, |P x - Q x| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro x hx
    by_cases hS : S x
    · simp [hS]
    · simpa [hS] using abs_nonneg (P x - Q x)
  unfold totalVariation
  linarith

/-- Conditioning is quantitatively stable when the target parent probability is bounded below. -/
theorem conditional_entry_error {n : ℕ} (T : Tree n) (M N : Fin n → Kernel)
    (ρ : Bool → ℝ) (hN : ∀ e, (N e).Stochastic) (e : Fin n) (i j : Bool)
    {γ : ℝ} (hγ : 0 < γ) (hmass : γ ≤ parentMass T M ρ e i) :
    γ * |(M e).entry i j - (N e).entry i j| ≤
      4 * totalVariation (joint T M ρ) (joint T N ρ) := by
  let u := parentMass T M ρ e i
  let v := parentMass T N ρ e i
  let D := totalVariation (joint T M ρ) (joint T N ρ)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hD : 0 ≤ D := tv_nonneg _ _
  have hpair : |u * (M e).entry i j - v * (N e).entry i j| ≤ 2 * D := by
    have hb := event_error (joint T M ρ) (joint T N ρ)
      (fun h => edgeObservation T e h = (i, j))
    change |pairMass T M ρ e i j - pairMass T N ρ e i j| ≤ 2 * D at hb
    simpa only [pairMass_formula] using hb
  have hparent : |v - u| ≤ 2 * D := by
    have hb := event_error (joint T M ρ) (joint T N ρ)
      (fun h => (edgeObservation T e h).1 = i)
    change |u - v| ≤ 2 * D at hb
    simpa only [abs_sub_comm] using hb
  have hn : |(N e).entry i j| ≤ 1 := by
    rw [abs_of_nonneg (entry_nonneg (hN e) i j)]
    exact entry_le_one (hN e) i j
  have hprod : |v - u| * |(N e).entry i j| ≤ 2 * D := by
    calc
      _ ≤ (2 * D) * |(N e).entry i j| := mul_le_mul_of_nonneg_right hparent (abs_nonneg _)
      _ ≤ (2 * D) * 1 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := mul_one _
  have htri := abs_add_le (u * (M e).entry i j - v * (N e).entry i j)
    ((v - u) * (N e).entry i j)
  rw [show u * (M e).entry i j - v * (N e).entry i j + (v - u) * (N e).entry i j =
    u * ((M e).entry i j - (N e).entry i j) by ring, abs_mul,
    abs_of_nonneg hu, abs_mul] at htri
  have huBound : u * |(M e).entry i j - (N e).entry i j| ≤ 4 * D := by linarith
  exact (mul_le_mul_of_nonneg_right hmass (abs_nonneg _)).trans huBound

theorem distribution_approximable {n : ℕ} (T : Tree n) (M : Fin n → Kernel)
    (ρ : Bool → ℝ) (hnd : Nondegenerate T M ρ)
    (h : DistributionApproximable T M ρ) : Approximable M := by
  obtain ⟨γ, hγ, hmass⟩ := hnd
  intro ε hε
  obtain ⟨A, hA, m, hm, hTV⟩ := h (ε * γ / 4) (by positivity)
  rw [subdividedMarginal_eq_joint] at hTV
  have hTV' : totalVariation (joint T M ρ) (joint T (fun e => A.power (m e)) ρ) < ε * γ / 4 := by
    rwa [tv_symm]
  refine ⟨A, hA, m, hm, ?_⟩
  intro e
  have hentry : ∀ i j, |(M e).entry i j - (A.power (m e)).entry i j| < ε := by
    intro i j
    have hb := conditional_entry_error T M (fun e => A.power (m e)) ρ
      (fun e => power_stochastic hA _) e i j hγ (hmass e i)
    apply (mul_lt_mul_iff_right₀ hγ).1
    nlinarith
  constructor
  · simpa only [Kernel.entry, abs_sub_comm] using hentry false true
  · simpa only [Kernel.entry, abs_sub_comm] using hentry true false

/-- Complete fully observed distribution criterion away from zero parent probabilities. -/
theorem distribution_approx_iff {n : ℕ} (T : Tree n) (M : Fin n → Kernel)
    (ρ : Bool → ℝ) (hM : ∀ e, (M e).Stochastic) (hρ : RootLaw ρ)
    (hnd : Nondegenerate T M ρ) :
    DistributionApproximable T M ρ ↔ Classified M := by
  constructor
  · intro h
    exact approximable_classified hM (distribution_approximable T M ρ hnd h)
  · intro h
    exact approximable_distribution T M ρ hM hρ (classified_approximable h)

theorem approximable_precomp {E F : Type*} {M : E → Kernel}
    (h : Approximable M) (f : F → E) : Approximable (M ∘ f) := by
  intro ε hε
  obtain ⟨A, hA, m, hm, hc⟩ := h ε hε
  exact ⟨A, hA, m ∘ f, fun e => hm (f e), fun e => hc (f e)⟩

theorem uniformRoot_law : RootLaw uniformRoot := by
  constructor
  · intro b; norm_num [uniformRoot]
  · norm_num [uniformRoot, Fintype.sum_bool]

theorem star_stochastic (e : Fin 2) : (starKernels e).Stochastic := by
  unfold starKernels
  split_ifs <;> exact obstruction_stochastic _

private theorem star_parent (e : Fin 2) (h : History 3) :
    (edgeObservation star e h).1 = h.1.1.2 := by
  change (edgeObservation (.add (.add .root (Fin.last 0)) (Fin.last 0).castSucc) e h).1 = _
  refine Fin.lastCases ?_ (fun f => ?_) e
  · simp only [edgeObservation, state, Fin.lastCases_last, Fin.lastCases_castSucc]
  · have hf : f = Fin.last 0 := Subsingleton.elim _ _
    subst f
    simp only [edgeObservation, state, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem star_joint_factor (h : History 3) :
    joint star starKernels uniformRoot h =
      (uniformRoot h.1.1.2 * (starKernels ((Fin.last 0).castSucc)).entry h.1.1.2 h.1.2) *
        (starKernels (Fin.last 1)).entry h.1.1.2 h.2 := by
  change joint (.add (.add .root (Fin.last 0)) (Fin.last 0).castSucc) starKernels uniformRoot h = _
  simp only [joint, state, Fin.lastCases_castSucc, Fin.lastCases_last]

theorem star_nondegenerate : Nondegenerate star starKernels uniformRoot := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro e i
  unfold parentMass eventMass
  simp only [star_parent, star_joint_factor]
  let P : History 1 → ℝ := fun h => uniformRoot h.2
  let A := starKernels (Fin.last 0).castSucc
  let B := starKernels (Fin.last 1)
  let P₁ : History 2 → ℝ := fun h => P h.1 * A.entry h.1.2 h.2
  have h0 := sum_extension_event P A (fun h => h.2) (fun h => h.2 = i)
  have h1 := sum_extension_event P₁ B (fun h => h.1.2) (fun h => h.1.2 = i)
  have hsum : (∑ h : History 1, if h.2 = i then P h else 0) = 1 / 2 := by
    change (∑ h : PUnit × Bool, if h.2 = i then uniformRoot h.2 else 0) = 1 / 2
    rw [Fintype.sum_prod_type]
    simp [uniformRoot]
  exact le_of_eq (hsum.symm.trans (h0.symm.trans h1.symm))

theorem star_joint_positive : ∀ h, 0 < joint star starKernels uniformRoot h := by
  intro h
  rw [star_joint_factor]
  have pos (e : Fin 2) (i j : Bool) : 0 < (starKernels e).entry i j := by
    fin_cases e <;> cases i <;> cases j <;>
      norm_num [starKernels, obstruction, spectral, Kernel.entry]
  exact mul_pos (mul_pos (by norm_num [uniformRoot]) (pos _ _ _)) (pos _ _ _)

theorem star_not_distribution_approximable :
    ¬DistributionApproximable star starKernels uniformRoot := by
  intro h
  have hp := distribution_approximable star starKernels uniformRoot star_nondegenerate h
  have he := approximable_precomp hp (fun b : Bool => if b then (1 : Fin 2) else 0)
  have hfun : (starKernels ∘ (fun b : Bool => if b then (1 : Fin 2) else 0)) = obstruction := by
    funext b
    cases b <;> simp [starKernels, Function.comp_def]
  rw [hfun] at he
  exact obstruction_not_approximable he

theorem star_obstruction :
    (∀ h, 0 < joint star starKernels uniformRoot h) ∧
    ¬DistributionApproximable star starKernels uniformRoot :=
  ⟨star_joint_positive, star_not_distribution_approximable⟩

end SubdivisionClosure
