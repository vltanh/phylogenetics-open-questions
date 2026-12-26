import AkutsuPseudocount.Scalar

open scoped BigOperators
noncomputable section

namespace AkutsuPseudocount

variable {J A R C : Type*}

theorem nonnegativeProfile_zero : NonnegativeProfile (0 : Profile J A) := by
  intro j a
  simp

theorem NonnegativeProfile.add {p r : Profile J A}
    (hp : NonnegativeProfile p) (hr : NonnegativeProfile r) :
    NonnegativeProfile (p + r) := by
  intro j a
  exact add_nonneg (hp j a) (hr j a)

theorem NonnegativeProfile.smul {p : Profile J A} (hp : NonnegativeProfile p)
    {t : ℝ} (ht : 0 ≤ t) : NonnegativeProfile (t • p) := by
  intro j a
  exact mul_nonneg ht (hp j a)

theorem nonnegativeProfile_sum [Fintype R] (v : R → Profile J A)
    (hv : ∀ i, NonnegativeProfile (v i)) :
    NonnegativeProfile (∑ i, v i) := by
  intro j a
  simpa only [Finset.sum_apply] using Finset.sum_nonneg (fun i _ => hv i j a)

theorem nonnegativeProfile_sum_on (s : Finset R) (v : R → Profile J A)
    (hv : ∀ i, NonnegativeProfile (v i)) :
    NonnegativeProfile (∑ i ∈ s, v i) := by
  intro j a
  simpa only [Finset.sum_apply] using Finset.sum_nonneg (fun i _ => hv i j a)

theorem nonnegativeProfile_average [Fintype C] (v : C → Profile J A)
    (hv : ∀ c, NonnegativeProfile (v c)) : NonnegativeProfile (average v) :=
  (nonnegativeProfile_sum v hv).smul (by positivity)

theorem convex_nonnegativeProfile :
    Convex ℝ {p : Profile J A | NonnegativeProfile p} := by
  intro p hp r hr a b ha hb _
  exact (hp.smul ha).add (hr.smul hb)

/-- Convexity is on actual nonnegative frequency matrices, including boundary zeros. -/
theorem information_convex [Fintype J] [Fintype A] (q : A → ℝ)
    (hq : ∀ a, 0 < q a) :
    ConvexOn ℝ {p : Profile J A | NonnegativeProfile p} (information q) := by
  refine ⟨convex_nonnegativeProfile, ?_⟩
  intro p hp r hr a b ha hb hab
  have hatom (j : J) (s : A) :
      q s * klAtom ((a * p j s + b * r j s) / q s) ≤
        a * (q s * klAtom (p j s / q s)) +
          b * (q s * klAtom (r j s / q s)) := by
    have h := convexOn_klAtom.2
      (show p j s / q s ∈ Set.Ici (0 : ℝ) from div_nonneg (hp j s) (hq s).le)
      (show r j s / q s ∈ Set.Ici (0 : ℝ) from div_nonneg (hr j s) (hq s).le)
      ha hb hab
    have h' := mul_le_mul_of_nonneg_left h (hq s).le
    simpa only [smul_eq_mul, add_div, mul_div_assoc, mul_add,
      mul_left_comm, mul_assoc] using h'
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) =>
    Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset A)) => hatom j s))
  have h := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (Fintype.card J : ℝ)⁻¹ by positivity)
  simpa only [information, relativeEntropy, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm, mul_assoc] using h

theorem smoothProfile_nonnegative (q : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1) {p : Profile J A}
    (hp : NonnegativeProfile p) : NonnegativeProfile (smoothProfile eps q p) := by
  intro j a
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr he1) (hp j a))
    (mul_nonneg he0 (hq a))

theorem smoothedInformation_convex [Fintype J] [Fintype A] (q : A → ℝ)
    (hq : ∀ a, 0 < q a) {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1) :
    ConvexOn ℝ {p : Profile J A | NonnegativeProfile p}
      (smoothedInformation eps q) := by
  refine ⟨convex_nonnegativeProfile, ?_⟩
  intro p hp r hr a b ha hb hab
  have h := (information_convex q hq).2
    (smoothProfile_nonnegative q (fun s => (hq s).le) he0 he1 hp)
    (smoothProfile_nonnegative q (fun s => (hq s).le) he0 he1 hr) ha hb hab
  have heq : smoothProfile eps q (a • p + b • r) =
      a • smoothProfile eps q p + b • smoothProfile eps q r := by
    ext j s
    simp only [smoothProfile, smooth, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hscale := congrArg (fun z : ℝ => z * (eps * q s)) hab
    nlinarith [hscale]
  simpa only [smoothedInformation, heq, smul_eq_mul] using h

/-- Rounding one group of copies requires considering only its already chosen starts. -/
theorem round_one_group [Fintype C] [Nonempty C]
    (F : Profile J A → ℝ)
    (hF : ConvexOn ℝ {p : Profile J A | NonnegativeProfile p} F)
    (base : Profile J A) (hb : NonnegativeProfile base)
    (v : C → Profile J A) (hv : ∀ c, NonnegativeProfile (v c)) :
    ∃ c, F (base + average v) ≤ F (base + v c) := by
  classical
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have havg : (Finset.univ : Finset C).centerMass (fun _ => (1 : ℝ))
      (fun c => base + v c) = base + average v := by
    ext j a
    simp only [Finset.centerMass, average, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, one_mul, one_smul, Finset.sum_add_distrib, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne']
    simp only [Pi.mul_apply, Pi.natCast_apply]
  obtain ⟨c, _, h⟩ := hF.exists_ge_of_centerMass
    (t := (Finset.univ : Finset C)) (w := fun _ => (1 : ℝ))
    (p := fun c => base + v c) (by intro i _; norm_num)
    (by simpa using hc) (fun c _ => hb.add (hv c))
  exact ⟨c, by simpa only [havg] using h⟩

/-- Sequential rounding of finitely many groups; previously rounded groups stay fixed. -/
theorem round_groups [Fintype C] [Nonempty C]
    (F : Profile J A → ℝ)
    (hF : ConvexOn ℝ {p : Profile J A | NonnegativeProfile p} F)
    (s : Finset R) (base : Profile J A) (hb : NonnegativeProfile base)
    (v : R → C → Profile J A) (hv : ∀ i c, NonnegativeProfile (v i c)) :
    ∃ select : R → C,
      F (base + ∑ i ∈ s, average (v i)) ≤ F (base + ∑ i ∈ s, v i (select i)) := by
  classical
  induction s using Finset.induction_on generalizing base with
  | empty =>
      exact ⟨fun _ => Classical.arbitrary C, by simp⟩
  | @insert i s hi ih =>
      have hrest : NonnegativeProfile (∑ k ∈ s, average (v k)) :=
        nonnegativeProfile_sum_on s _ (fun k => nonnegativeProfile_average _ (hv k))
      obtain ⟨c, hc⟩ := round_one_group F hF
        (base + ∑ k ∈ s, average (v k)) (hb.add hrest) (v i) (hv i)
      obtain ⟨select, hs⟩ := ih (base + v i c) (hb.add (hv i c))
      refine ⟨Function.update select i c, ?_⟩
      have heq : (∑ k ∈ s, v k (Function.update select i c k)) =
          ∑ k ∈ s, v k (select k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hki : k ≠ i := by intro he; subst k; exact hi hk
        rw [Function.update_of_ne hki]
      calc
        F (base + ∑ k ∈ insert i s, average (v k)) =
            F ((base + ∑ k ∈ s, average (v k)) + average (v i)) := by
              rw [Finset.sum_insert hi]
              congr 1
              abel
        _ ≤ F ((base + ∑ k ∈ s, average (v k)) + v i c) := hc
        _ = F ((base + v i c) + ∑ k ∈ s, average (v k)) := by congr 1; abel
        _ ≤ F ((base + v i c) + ∑ k ∈ s, v k (select k)) := hs
        _ = F (base + ∑ k ∈ insert i s, v k (Function.update select i c k)) := by
          rw [Finset.sum_insert hi, Function.update_self, heq]
          congr 1
          abel

theorem LocalInstance.rowProfile_nonnegative [DecidableEq A]
    (I : LocalInstance R A) (i : R) (s : I.Start i) :
    NonnegativeProfile (I.rowProfile i s) := by
  intro j a
  simp only [LocalInstance.rowProfile]
  split <;> norm_num

theorem LocalInstance.profile_nonnegative [Fintype R] [DecidableEq A]
    (I : LocalInstance R A) (x : I.Choice) : NonnegativeProfile (I.profile x) :=
  nonnegativeProfile_average _ (fun i => I.rowProfile_nonnegative i (x i))

/-- Flattening a replicated instance gives the nested average of independently chosen copies. -/
theorem LocalInstance.replicated_profile [Fintype R] [Fintype C] [DecidableEq A]
    (I : LocalInstance R A) (x : (I.replicate C).Choice) :
    (I.replicate C).profile x =
      ∑ i, average (fun c => (Fintype.card R : ℝ)⁻¹ • I.rowProfile i (x (i,c))) := by
  simp only [LocalInstance.profile, average, Fintype.card_prod, Nat.cast_mul,
    mul_inv_rev, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  rfl

/-- Feasible row replication preserves every original profile exactly. -/
theorem LocalInstance.lift_profile [Fintype R] [Fintype C] [Nonempty C]
    [DecidableEq A] (I : LocalInstance R A) (x : I.Choice) :
    (I.replicate C).profile (I.liftChoice x) = I.profile x := by
  have hc : (Fintype.card C : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [I.replicated_profile]
  ext j a
  simp [LocalInstance.profile, LocalInstance.liftChoice, average, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  calc
    _ = ((Fintype.card C : ℝ)⁻¹ * Fintype.card C) *
        ((Fintype.card R : ℝ)⁻¹ * ∑ i, I.rowProfile i (x i) j a) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

/-- Every feasible independently aligned set of copies rounds to a feasible original alignment. -/
theorem LocalInstance.round_copies [Fintype R] [Fintype C] [Nonempty C]
    [Fintype A] [DecidableEq A] (I : LocalInstance R A)
    (q : A → ℝ) (hq : ∀ a, 0 < q a) {eps : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (x : (I.replicate C).Choice) :
    ∃ y : I.Choice,
      smoothedInformation eps q ((I.replicate C).profile x) ≤
        smoothedInformation eps q (I.profile y) := by
  let v : R → C → Profile (Fin I.width) A :=
    fun i c => (Fintype.card R : ℝ)⁻¹ • I.rowProfile i (x (i,c))
  have hv : ∀ i c, NonnegativeProfile (v i c) := by
    intro i c
    exact (I.rowProfile_nonnegative i (x (i,c))).smul (by positivity)
  obtain ⟨select, hs⟩ := round_groups (smoothedInformation eps q)
    (smoothedInformation_convex q hq he0 he1) Finset.univ 0
    nonnegativeProfile_zero v hv
  refine ⟨fun i => x (i, select i), ?_⟩
  have hProfile : I.profile (fun i => x (i, select i)) = ∑ i, v i (select i) := by
    simp only [LocalInstance.profile, average, v, Finset.smul_sum]
  rw [I.replicated_profile, hProfile]
  simp only [zero_add] at hs
  exact hs

end AkutsuPseudocount
end
