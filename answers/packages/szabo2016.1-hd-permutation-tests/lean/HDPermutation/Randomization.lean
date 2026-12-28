module

public import HDPermutation.Rank

@[expose] public section

/-! Finite exact and fixed-sample Monte Carlo randomization validity.

All probability statements below are written as inequalities for nonnegative
finite weights. Dividing by the total weight gives the corresponding rejection
probability. In particular, no independence of the taxa is an assumption.
-/

noncomputable section

open scoped Classical

namespace HDPermutation

open scoped BigOperators

/- BEGIN CHALLENGE DEFINITIONS -/

def orbitScores {G Ω B : Type*} [Group G] [MulAction G Ω]
    (statistic : Ω → B) (x : Ω) (g : G) : B := statistic (g • x)

/-- Independently drawn group elements, including a temporary distinguished draw. -/
def allDrawScores {G Ω I B : Type*} [Group G] [MulAction G Ω]
    (statistic : Ω → B) (z : Ω × (I → G)) (j : I) : B :=
  statistic (z.2 j • z.1)

/-- The distinguished coordinate is the observed data; its draw is unused. -/
def identityDrawScores {G Ω I B : Type*} [Group G] [MulAction G Ω]
    [DecidableEq I] (statistic : Ω → B) (i : I) (z : Ω × (I → G)) (j : I) : B :=
  if j = i then statistic z.1 else statistic (z.2 j • z.1)

/-- Literal observed score followed by b independently sampled group scores. -/
def plusOneScores {G Ω B : Type*} [Group G] [MulAction G Ω]
    (statistic : Ω → B) (b : ℕ) (z : Ω × (Fin b → G)) : Fin (b + 1) → B :=
  Fin.cons (statistic z.1) (fun j => statistic (z.2 j • z.1))

/- END CHALLENGE DEFINITIONS -/

theorem upperRank_reindex {I B : Type*} [Fintype I] [LinearOrder B]
    (score : I → B) (p : Equiv.Perm I) (i : I) :
    upperRank (fun j => score (p j)) i = upperRank score (p i) := by
  classical
  unfold upperRank
  apply Finset.card_bij (fun j _ => p j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro a _ b _ hab
    exact p.injective hab
  · intro j hj
    refine ⟨p.symm j, ?_, p.apply_symm_apply j⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      p.apply_symm_apply] using (Finset.mem_filter.mp hj).2

/-- An actual weight-preserving outcome bijection transports a rejection mass. -/
theorem rejectionMass_transport {Ω I B : Type*} [Fintype Ω] [Fintype I]
    [LinearOrder B] (weight : Ω → ℝ) (score : Ω → I → B) (k : ℕ)
    (e : Equiv.Perm Ω) (p : Equiv.Perm I)
    (hw : ∀ x, weight (e x) = weight x)
    (hs : ∀ x j, score (e x) j = score x (p j)) (i : I) :
    rejectionMass weight score k i = rejectionMass weight score k (p i) := by
  classical
  unfold rejectionMass
  calc
    (∑ x, if upperRank (score x) i ≤ k then weight x else 0) =
        ∑ x, if upperRank (score (e x)) i ≤ k then weight (e x) else 0 :=
      (Equiv.sum_comp e _).symm
    _ = ∑ x, if upperRank (score x) (p i) ≤ k then weight x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      have hscore : score (e x) = fun j => score x (p j) := funext (hs x)
      rw [hscore, upperRank_reindex, hw x]

def actionEquiv {G Ω : Type*} [Group G] [MulAction G Ω] (g : G) : Equiv.Perm Ω where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x

def rightMulEquiv {G : Type*} [Group G] (g : G) : Equiv.Perm G where
  toFun h := h * g
  invFun h := h * g⁻¹
  left_inv h := by simp [mul_assoc]
  right_inv h := by simp [mul_assoc]

/-- Exact group randomization is valid under an invariant finite null law.
The rank is the nonstrict tail numerator over the whole finite group. -/
theorem exact_group_rank_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B)
    (hw : ∀ x, 0 ≤ weight x)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (k : ℕ) :
    (Fintype.card G : ℝ) *
        rejectionMass weight (orbitScores statistic) k (1 : G) ≤
      (k : ℝ) * ∑ x, weight x := by
  apply exchangeable_rank_bound weight (orbitScores statistic) hw k
  intro g
  have h := rejectionMass_transport weight (orbitScores statistic) k
    (actionEquiv g) (rightMulEquiv g)
    (fun x => hinv g x)
    (fun x j => by simp only [orbitScores, actionEquiv, rightMulEquiv, Equiv.coe_fn_mk, mul_smul])
    (1 : G)
  simpa only [rightMulEquiv, Equiv.coe_fn_mk, one_mul] using h.symm

def drawReindex {G Ω I : Type*} (p : Equiv.Perm I) :
    Equiv.Perm (Ω × (I → G)) where
  toFun z := (z.1, fun j => z.2 (p j))
  invFun z := (z.1, fun j => z.2 (p.symm j))
  left_inv z := by
    apply Prod.ext
    · rfl
    · funext j
      exact congrArg z.2 (p.apply_symm_apply j)
  right_inv z := by
    apply Prod.ext
    · rfl
    · funext j
      exact congrArg z.2 (p.symm_apply_apply j)

/-- With all draws random, exchangeability follows from reindexing those draws. -/
theorem all_draws_rank_bound {G Ω I B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [Fintype I] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (i : I) (k : ℕ) :
    (Fintype.card I : ℝ) *
        rejectionMass (fun z : Ω × (I → G) => weight z.1)
          (allDrawScores statistic) k i ≤
      (k : ℝ) * ∑ z : Ω × (I → G), weight z.1 := by
  classical
  apply exchangeable_rank_bound (fun z : Ω × (I → G) => weight z.1)
    (allDrawScores statistic) (fun z => hw z.1) k
  intro j
  have h := rejectionMass_transport (fun z : Ω × (I → G) => weight z.1)
    (allDrawScores statistic) k (drawReindex (Equiv.swap i j)) (Equiv.swap i j)
    (fun _ => rfl) (fun _ _ => rfl) i
  simpa only [Equiv.swap_apply_left] using h.symm

/-- Rebase at draw i, retaining its value in the otherwise unused i-coordinate.
This is a bijection, including for noncommutative groups. -/
def rebaseDraws {G Ω I : Type*} [Group G] [MulAction G Ω]
    [DecidableEq I] (i : I) : Equiv.Perm (Ω × (I → G)) where
  toFun z := (z.2 i • z.1,
    fun j => if j = i then z.2 i else z.2 j * (z.2 i)⁻¹)
  invFun z := ((z.2 i)⁻¹ • z.1,
    fun j => if j = i then z.2 i else z.2 j * z.2 i)
  left_inv z := by
    apply Prod.ext
    · simp
    · funext j
      by_cases h : j = i <;> simp [h, mul_assoc]
  right_inv z := by
    apply Prod.ext
    · simp
    · funext j
      by_cases h : j = i <;> simp [h, mul_assoc]

theorem rebase_score {G Ω I B : Type*} [Group G] [MulAction G Ω]
    [DecidableEq I] (statistic : Ω → B) (i : I) (z : Ω × (I → G)) :
    identityDrawScores statistic i (rebaseDraws i z) = allDrawScores statistic z := by
  funext j
  by_cases h : j = i
  · subst j
    simp [identityDrawScores, rebaseDraws, allDrawScores]
  · simp [identityDrawScores, rebaseDraws, allDrawScores, h, mul_smul]

/-- Invariance of the data law makes the identity-observed experiment equal in
law, for rejection purposes, to the exchangeable all-draws experiment. -/
theorem identity_rejectionMass_eq {G Ω I B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [Fintype I] [MulAction G Ω] [DecidableEq I] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (i : I) (k : ℕ) :
    rejectionMass (fun z : Ω × (I → G) => weight z.1)
        (identityDrawScores statistic i) k i =
      rejectionMass (fun z : Ω × (I → G) => weight z.1)
        (allDrawScores statistic) k i := by
  classical
  unfold rejectionMass
  calc
    (∑ z : Ω × (I → G),
        if upperRank (identityDrawScores statistic i z) i ≤ k then weight z.1 else 0) =
        ∑ z : Ω × (I → G),
          if upperRank (identityDrawScores statistic i (rebaseDraws i z)) i ≤ k
          then weight (rebaseDraws i z).1 else 0 :=
      (Equiv.sum_comp (rebaseDraws i) _).symm
    _ = ∑ z : Ω × (I → G),
        if upperRank (allDrawScores statistic z) i ≤ k then weight z.1 else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [rebase_score]
      change (if upperRank (allDrawScores statistic z) i ≤ k
        then weight (z.2 i • z.1) else 0) = _
      rw [hinv]

theorem identity_draws_rank_bound {G Ω I B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [Fintype I] [MulAction G Ω] [DecidableEq I] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (i : I) (k : ℕ) :
    (Fintype.card I : ℝ) *
        rejectionMass (fun z : Ω × (I → G) => weight z.1)
          (identityDrawScores statistic i) k i ≤
      (k : ℝ) * ∑ z : Ω × (I → G), weight z.1 := by
  rw [identity_rejectionMass_eq weight statistic hinv]
  have h := all_draws_rank_bound (G := G) weight statistic hw i k
  have he : (fun a b : I => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [he] at h
  exact h

theorem identity_cons_score {G Ω B : Type*} [Group G] [MulAction G Ω]
    (statistic : Ω → B) (b : ℕ) (x : Ω) (a : G) (g : Fin b → G) :
    identityDrawScores statistic (0 : Fin (b + 1)) (x, Fin.cons a g) =
      plusOneScores statistic b (x, g) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [identityDrawScores, plusOneScores]
  · simp [identityDrawScores, plusOneScores]

/-- The upper rank is exactly 1 plus the nonstrict Monte Carlo exceedance count. -/
theorem plus_one_rank_formula {G Ω B : Type*} [Group G] [MulAction G Ω]
    [LinearOrder B] (statistic : Ω → B) (b : ℕ) (z : Ω × (Fin b → G)) :
    upperRank (plusOneScores statistic b z) 0 =
      1 + (Finset.univ.filter fun j : Fin b =>
        statistic z.1 ≤ statistic (z.2 j • z.1)).card := by
  classical
  unfold upperRank
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
  simp [plusOneScores]

/-- Remove the temporary, unused distinguished draw from a finite experiment. -/
theorem sum_forget_first_draw {G Ω : Type*} [Fintype G] [Fintype Ω]
    (b : ℕ) (f : Ω × (Fin b → G) → ℝ) :
    (∑ z : Ω × (Fin (b + 1) → G), f (z.1, Fin.tail z.2)) =
      (Fintype.card G : ℝ) * ∑ z : Ω × (Fin b → G), f z := by
  classical
  simp only [Fintype.sum_prod_type]
  calc
    (∑ x, ∑ g : Fin (b + 1) → G, f (x, Fin.tail g)) =
        ∑ x, ∑ ag : G × (Fin b → G), f (x, ag.2) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b + 1) => G))
        (fun g => f (x, Fin.tail g))).symm.trans (by simp)
    _ = (Fintype.card G : ℝ) * ∑ x, ∑ g : Fin b → G, f (x, g) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [Finset.mul_sum]

/-- Finite-sample plus-one validity, with b genuinely random draws and the
observed identity score. b and the statistic are fixed before sampling. -/
theorem monte_carlo_plus_one_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (b k : ℕ) :
    ((b + 1 : ℕ) : ℝ) *
        rejectionMass (fun z : Ω × (Fin b → G) => weight z.1)
          (plusOneScores statistic b) k (0 : Fin (b + 1)) ≤
      (k : ℝ) * ∑ z : Ω × (Fin b → G), weight z.1 := by
  classical
  have h := identity_draws_rank_bound weight statistic hw hinv
    (0 : Fin (b + 1)) k
  have hscore (z : Ω × (Fin (b + 1) → G)) :
      identityDrawScores statistic (0 : Fin (b + 1)) z =
        plusOneScores statistic b (z.1, Fin.tail z.2) := by
    simpa only [Fin.cons_self_tail] using
      identity_cons_score statistic b z.1 (z.2 0) (Fin.tail z.2)
  have hmass :
      rejectionMass (fun z : Ω × (Fin (b + 1) → G) => weight z.1)
          (identityDrawScores statistic (0 : Fin (b + 1))) k 0 =
        (Fintype.card G : ℝ) *
          rejectionMass (fun z : Ω × (Fin b → G) => weight z.1)
            (plusOneScores statistic b) k 0 := by
    unfold rejectionMass
    simp only [hscore]
    exact sum_forget_first_draw b (fun z =>
      if upperRank (plusOneScores statistic b z) 0 ≤ k then weight z.1 else 0)
  have htotal : (∑ z : Ω × (Fin (b + 1) → G), weight z.1) =
      (Fintype.card G : ℝ) * ∑ z : Ω × (Fin b → G), weight z.1 :=
    sum_forget_first_draw b (fun z => weight z.1)
  rw [hmass, htotal, Fintype.card_fin] at h
  have hG : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast Fintype.card_pos
  have h' : (Fintype.card G : ℝ) *
      (((b + 1 : ℕ) : ℝ) *
        rejectionMass (fun z : Ω × (Fin b → G) => weight z.1)
          (plusOneScores statistic b) k (0 : Fin (b + 1))) ≤
      (Fintype.card G : ℝ) *
        ((k : ℝ) * ∑ z : Ω × (Fin b → G), weight z.1) := by
    simpa only [mul_left_comm] using h
  exact le_of_mul_le_mul_left h' hG

/-- Arithmetic normalization of either finite-weight validity bound. -/
theorem normalized_rank_bound (n k : ℕ) (hn : 0 < n) (mass total : ℝ)
    (htotal : 0 < total) (h : (n : ℝ) * mass ≤ (k : ℝ) * total) :
    mass / total ≤ (k : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_iff₀ htotal hn').mpr
  simpa only [mul_comm] using h

/-- Uniform independent group draws contribute exactly the stated denominator. -/
theorem draw_total_weight {G Ω I : Type*} [Fintype G] [Fintype Ω] [Fintype I]
    (weight : Ω → ℝ) :
    (∑ z : Ω × (I → G), weight z.1) =
      ((Fintype.card G ^ Fintype.card I : ℕ) : ℝ) * ∑ x, weight x := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
  rw [Finset.mul_sum]

/-- Exact rejection probability at every attainable level k / |G|. -/
theorem exact_group_probability_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hnorm : ∑ x, weight x = 1)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (k : ℕ) :
    rejectionMass weight (orbitScores statistic) k (1 : G) ≤
      (k : ℝ) / Fintype.card G := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hG).mpr
  have h := exact_group_rank_bound weight statistic hw hinv k
  simpa only [hnorm, mul_one, mul_comm] using h

/-- Plus-one rejection probability at every attainable level k / (b+1).
The denominator |G|^b explicitly represents b independent uniform draws. -/
theorem monte_carlo_probability_bound {G Ω B : Type*} [Group G] [Fintype G]
    [Fintype Ω] [MulAction G Ω] [LinearOrder B]
    (weight : Ω → ℝ) (statistic : Ω → B) (hw : ∀ x, 0 ≤ weight x)
    (hnorm : ∑ x, weight x = 1)
    (hinv : ∀ (g : G) x, weight (g • x) = weight x) (b k : ℕ) :
    rejectionMass (fun z : Ω × (Fin b → G) => weight z.1)
        (plusOneScores statistic b) k (0 : Fin (b + 1)) /
          ((Fintype.card G ^ b : ℕ) : ℝ) ≤
      (k : ℝ) / (b + 1 : ℕ) := by
  have htotal : (∑ z : Ω × (Fin b → G), weight z.1) =
      ((Fintype.card G ^ b : ℕ) : ℝ) := by
    have h := draw_total_weight (G := G) (I := Fin b) weight
    have he : (fun a b : Fin b => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin b)) := Subsingleton.elim _ _
    rw [he] at h
    simpa only [Fintype.card_fin, hnorm, mul_one] using h
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hpos : (0 : ℝ) < ((Fintype.card G ^ b : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hG b
  have h := monte_carlo_plus_one_bound weight statistic hw hinv b k
  rw [htotal] at h
  exact normalized_rank_bound (b + 1) k (by omega) _ _ hpos h

end HDPermutation
