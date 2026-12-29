module

public import IndependentSwitching.Cube
public import IndependentSwitching.PersistentDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Finset Matrix

section

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

theorem uniformMean_mul (c : ℝ) (f : I → ℝ) :
    uniformMean (fun i => c * f i) = c * uniformMean f := by
  rw [uniformMean, ← mul_sum, uniformMean, mul_left_comm]

theorem uniformMean_const [Nonempty I] (c : ℝ) :
    uniformMean (fun _ : I => c) = c := by
  simp [uniformMean, ← mul_assoc]

theorem uniformMean_add (f g : I → ℝ) :
    uniformMean (fun i => f i + g i) = uniformMean f + uniformMean g := by
  simp only [uniformMean, sum_add_distrib, mul_add]

theorem uniformMean_sub (f g : I → ℝ) :
    uniformMean (fun i => f i - g i) = uniformMean f - uniformMean g := by
  simp only [uniformMean, sum_sub_distrib, mul_sub]

theorem uniformMean_le (f g : I → ℝ) (h : ∀ i, f i ≤ g i) :
    uniformMean f ≤ uniformMean g := by
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i))
    (by unfold uniformWeight; positivity)

theorem uniformMean_lt [Nonempty I] (f g : I → ℝ)
    (h : ∀ i, f i ≤ g i) (h' : ∃ i, f i < g i) :
    uniformMean f < uniformMean g := by
  obtain ⟨j,hj⟩ := h'
  exact mul_lt_mul_of_pos_left (sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,hj⟩) uniformWeight_pos

theorem uniformMean_test (P : I → R → ℝ) (f : R → ℝ) :
    ∑ r, uniformMean (fun i => P i r) * f r =
      uniformMean (fun i => ∑ r, P i r * f r) := by
  simp only [uniformMean, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]

private def reorder (M : Model I R) (e : I ≃ J) : Model J R where
  transition := fun s t => M.transition (e.symm s) (e.symm t)
  emission := fun s => M.emission (e.symm s)
  transition_nonneg := fun _ _ => M.transition_nonneg _ _
  transition_sum := fun s =>
    (Fintype.sum_equiv e.symm _ (M.transition (e.symm s)) (fun _ => rfl)).trans
      (M.transition_sum _)
  transition_symm := by
    ext s t
    exact congrFun (congrFun M.transition_symm (e.symm s)) (e.symm t)
  emission_nonneg := fun s => M.emission_nonneg (e.symm s)
  emission_sum := fun s => M.emission_sum (e.symm s)

end

variable {r : ℕ}

theorem join_persistent (p : Switches r) (x : Persistent p → Bool) (y : Fresh p → Bool)
    (i : Persistent p) : joinBits p x y i = x i := by
  unfold joinBits sortedBits
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dite_eq_left i.property]

theorem join_fresh (p : Switches r) (x : Persistent p → Bool) (y : Fresh p → Bool)
    (i : Fresh p) : joinBits p x y i = y i := by
  unfold joinBits sortedBits
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dite_eq_right i.property]

theorem split_kernel (p : Switches r) (x t : Persistent p → Bool)
    (y u : Fresh p → Bool) :
    cubeTransition p.val (joinBits p x y) (joinBits p t u) =
      cubeTransition (fun i : Persistent p => p.val i) x t * uniformWeight (Fresh p → Bool) := by
  unfold cubeTransition
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => p.val i ≠ 1/2)]
  have half (i : Fresh p) : bitTransition (p.val i) (joinBits p x y i) (joinBits p t u i) = 1/2 := by
    rw [not_not.mp i.property]
    unfold bitTransition
    split <;> norm_num
  simp only [join_persistent, half]
  have h (n : ℕ) : (1/2 : ℝ) ^ n = (2 ^ n)⁻¹ := by rw [one_div, inv_pow]
  simp only [uniformWeight, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    prod_const, card_univ, h]

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

omit [DecidableEq A] in
theorem fidelity_pos (μ : Mutation A) : 0 < fidelity μ := μ.property.2

omit [DecidableEq A] in
theorem fidelity_lt (hk : 0 < Fintype.card A) (μ : Mutation A) : fidelity μ < 1 :=
  sub_lt_self _ (mul_pos (by exact_mod_cast hk) μ.property.1)

theorem channel_score (hk : 1 < Fintype.card A) (C : Channel S a)
    (μ : Mutation A) (b : Fin C.r → Bool) (i : ActivePair S) :
    pairScore a i (C.emission μ b).mass = fidelity μ ^ distance C b i := by
  let D := fun _ : Unit => C
  let θ : Parameters D := ⟨(),μ,⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩
  exact emission_value hk (channel_path D θ) b i

theorem averaged_score {I : Type*} [Fintype I] [Nonempty I] (i : ActivePair S)
    (P : I → (X → A) → ℝ) :
    pairScore a i (fun s => uniformMean (fun t => P t s)) =
      uniformMean (fun t => pairScore a i (P t)) := by
  simp only [pairScore, contrast, letterPair]
  rw [uniformMean_test]
  simp only [div_eq_inv_mul, uniformMean_mul, uniformMean_sub, uniformMean_const]

theorem conditioned_score (hk : 1 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (p : Switches C.r) (x : Persistent p → Bool) (i : ActivePair S) :
    pairScore a i (conditioned C μ p x) =
      uniformMean (fun y => fidelity μ ^ distance C (joinBits p x y) i) := by
  unfold conditioned
  rw [averaged_score i (fun y => (C.emission μ (joinBits p x y)).mass)]
  simp only [channel_score hk]

theorem conditioned_separation (hk : 1 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (p : Switches C.r) : Function.Injective (conditioned C μ p) := by
  intro x t het
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h (s u : Persistent p → Bool) (hs : s i = false) (hu : u i = true) :
      pairScore a (C.landmark i) (conditioned C μ p u) <
        pairScore a (C.landmark i) (conditioned C μ p s) := by
    rw [conditioned_score hk, conditioned_score hk]
    have hlt (y : Fresh p → Bool) : fidelity μ ^ distance C (joinBits p u y) (C.landmark i) <
        fidelity μ ^ distance C (joinBits p s y) (C.landmark i) := by
      apply pow_right_strictAnti₀ (fidelity_pos μ) (fidelity_lt (by omega) μ)
      unfold distance
      rw [C.short i _ ((join_persistent p s y i).trans hs)]
      exact C.long i _ ((join_persistent p u y i).trans hu)
    exact uniformMean_lt _ _ (fun _ => (hlt _).le) ⟨fun _ => false,hlt _⟩
  cases hx : x i <;> cases ht : t i
  · exact hi (hx.trans ht.symm)
  · exact (h x t hx ht).ne (congrArg _ het.symm)
  · exact (h t x ht hx).ne (congrArg _ het)
  · exact hi (hx.trans ht.symm)

/-- `thm:persistent` Averaging all half-rate coordinates gives a separated nonsingular realization. -/
theorem persistent_model (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ : Parameters D) :
    ∃ M : Model (Persistent θ.2.2 → Bool) (X → A),
      M.emission = conditioned (D θ.1) θ.2.1 θ.2.2 ∧
      M.transition = (fun x t => cubeTransition (fun i : Persistent θ.2.2 => θ.2.2.val i) x t) ∧
      SameWordLaw (familyModel D θ) M ∧ Nonsingular M ∧ Separated M := by
  let p := θ.2.2
  let N := reorder (familyModel D θ) (sortedBits p)
  let q := fun i : Persistent p => p.val i
  let P : Matrix (Persistent p → Bool) (Persistent p → Bool) ℝ :=
    fun x t => cubeTransition q x t
  have hP : productRows N P := fun x y t u => split_kernel p x t y u
  obtain ⟨M,hM,hE,hL⟩ := reduced_exists N P hP
  have he : M.emission = conditioned (D θ.1) θ.2.1 p := hE
  have hw : SameWordLaw N (familyModel D θ) :=
    law_transport _ _ (sortedBits p).symm (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨M,he,hM,fun w => (hw w).symm.trans (hL w),?_,?_⟩
  · let Q : Matrix (Persistent p → Bool) (Persistent p → Bool) ℝ :=
      fun x t => ∏ i, inverseBitKernel (q i) (x i) (t i)
    have hQ : Q * M.transition = 1 := by rw [hM]; exact indexed_inverse q (fun i => i.property)
    intro v w h
    have hh := congrArg (fun u => Q *ᵥ u) h
    simpa only [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec] using hh
  · rw [Separated,he]
    exact conditioned_separation hk _ _ _

/-- `thm:persistent` The persistent orders give a sufficient block bound for comparison. -/
theorem pure_comparison (hk : 1 < Fintype.card A) (D : K → Channel S a) (θ φ : Parameters D)
    (hp : ∀ i, θ.2.2.val i ≠ 1/2) (n : ℕ)
    (hb : 2 ^ (D θ.1).r + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    SameWordLaw (familyModel D θ) (familyModel D φ) ∧
      ∃ e : (Fin (D θ.1).r → Bool) ≃ (Persistent φ.2.2 → Bool),
        ∀ b, ((D θ.1).emission θ.2.1 b).mass = conditioned (D φ.1) φ.2.1 φ.2.2 (e b) := by
  obtain ⟨M,hE,_,hM,hP,hS⟩ := persistent_model hk D φ
  have hsize : Fintype.card (Fin (D θ.1).r → Bool) +
      Fintype.card (Persistent φ.2.2 → Bool) ≤ n+1 := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using hb
  have hw := (block_law (familyModel D θ) M n hsize).mpr (fun w hlen =>
    (h w hlen).trans (hM w))
  have he := emission_separation hk θ.2.1.property.1 θ.2.1.property.2
    (channel_separation _) (channel_path D θ)
  obtain ⟨e,hg,_⟩ := hmm_identifiable _ _ (channel_nonsingular D θ hp) hP he hS hw
  rw [hE] at hg
  exact ⟨fun w => (hw w).trans (hM w).symm,e,fun b => funext (hg b)⟩

theorem nonhalf_equality (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m)
    (θ φ : Parameters D) (hp : ∀ i, θ.2.2.val i ≠ 1/2) (hq : ∀ i, φ.2.2.val i ≠ 1/2)
    (h : SameWordLaw (familyModel D θ) (familyModel D φ)) : θ = φ :=
  family_identification hk D pick m hd θ φ hp (.inr hq)
    (2 ^ (D θ.1).r + 2 ^ (D φ.1).r) (Nat.le_succ _) (fun w _ => h w)

/-- `thm:persistent` A block determines the persistent count, transition and conditional rows up to relabelling. -/
theorem persistent_equivalence (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (θ φ : Parameters D) (n : ℕ)
    (hb : 2 ^ Fintype.card (Persistent θ.2.2) + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1) :
    (∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) ↔
    Fintype.card (Persistent θ.2.2) = Fintype.card (Persistent φ.2.2) ∧
      ∃ e : (Persistent θ.2.2 → Bool) ≃ (Persistent φ.2.2 → Bool),
        (∀ b s, conditioned (D θ.1) θ.2.1 θ.2.2 b s =
          conditioned (D φ.1) φ.2.1 φ.2.2 (e b) s) ∧
        (∀ b c, cubeTransition (fun i : Persistent θ.2.2 => θ.2.2.val i) b c =
          cubeTransition (fun i : Persistent φ.2.2 => φ.2.2.val i) (e b) (e c)) := by
  obtain ⟨M,hE,hT,hM,hP,hS⟩ := persistent_model hk D θ
  obtain ⟨N,hF,hU,hN,hQ,hR⟩ := persistent_model hk D φ
  have hsize : Fintype.card (Persistent θ.2.2 → Bool) +
      Fintype.card (Persistent φ.2.2 → Bool) ≤ n+1 := by
    simpa only [Fintype.card_fun,Fintype.card_bool] using hb
  have he := block_identification M N hP hQ hS hR n hsize
  rw [hE,hF,hT,hU] at he
  constructor
  · intro hw
    obtain ⟨e,ha,ht⟩ := he.mp (fun w h => (hM w).symm.trans ((hw w h).trans (hN w)))
    refine ⟨?_,e,ha,ht⟩
    apply Nat.pow_right_injective (a := 2) le_rfl
    simpa only [Fintype.card_fun,Fintype.card_bool] using Fintype.card_congr e
  · rintro ⟨_,h⟩ w hw
    exact (hM w).trans ((he.mpr h w hw).trans (hN w).symm)

end IndependentSwitching
