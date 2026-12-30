module

public import IndependentSwitching.FamilyDefs
public import IndependentSwitching.Phylogeny

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

theorem channel_path (D : K → Channel S a) (θ : Parameters D) :
    pathEmissions S (D θ.1).history a θ.2.1.val (familyModel D θ) (D θ.1).labels :=
  (D θ.1).path _

theorem channel_site (D : K → Channel S a) (θ : Parameters D) (s : X → A) :
    wordProbability (familyModel D θ) [s] = siteLaw (D θ.1) θ.2.1 s := by
  simp only [wordProbability, wordVector]
  simp only [transition_one, Pi.one_apply, mul_one]
  rfl

theorem channel_adjacent (D : K → Channel S a) (θ : Parameters D) (s t : X → A) :
    wordProbability (familyModel D θ) [s,t] = adjacentLaw D θ s t := by
  let M := familyModel D θ
  have h (b) : wordVector M [t] b = M.emission b t := by simp [wordVector]
  change uniformWeight _ * ∑ b, M.emission b s *
    (∑ c, M.transition b c * wordVector M [t] c) = _
  simp only [h, Finset.mul_sum, uniformWeight, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, adjacentLaw, twoSiteMass, div_eq_inv_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  change M.emission b s * (M.transition b c * M.emission c t) =
    M.transition b c * M.emission b s * M.emission c t
  ring

theorem second_site (D : K → Channel S a) (θ : Parameters D) (s : X → A) :
    ∑ t, adjacentLaw D θ t s = siteLaw (D θ.1) θ.2.1 s := by
  simp only [← channel_adjacent, marginalize, channel_site]

theorem site_pair (C : Channel S a) (μ : Mutation A) (i : ActivePair S) :
    letterPair a i.val.1 i.val.2 (siteLaw C μ) =
      pairLaw μ.val C.history i.val.1 i.val.2 a a := by
  unfold pairLaw
  rw [resolution_average, uniformWeight, ← Fintype.card_congr C.labels]
  calc
    _ = (Fintype.card (Fin C.r → Bool) : ℝ)⁻¹ *
        ∑ b, letterPair a i.val.1 i.val.2 (C.emission μ b).mass := by
      simp only [letterPair, siteLaw, uniformWeight, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := congrArg _ (Fintype.sum_equiv C.labels _ _ (fun b => C.path μ b i))

theorem known_channel_mutation (hk : 1 < Fintype.card A) (C : Channel S a)
    (μ ν : Mutation A) (h : siteLaw C μ = siteLaw C ν) : μ = ν := by
  have hm := pair_law_matches S C.history C.history a hk μ.property.1 μ.property.2
    ν.property.1 ν.property.2 (by
      intro x hx y hy hxy
      let i : ActivePair S := ⟨(x,y),hx,hy,hxy⟩
      have he := site_pair C μ i
      rw [h] at he
      exact he.symm.trans (site_pair C ν i))
  have he := profile_unique S C.history C.fixedPath hm
  have h0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Nat.zero_lt_of_lt hk
  exact Subtype.ext (mul_left_cancel₀ h0.ne' (sub_right_injective he))

theorem known_channel_switches (hk : 1 < Fintype.card A) (C : Channel S a)
    (μ : Mutation A) (p q : Switches C.r)
    (h : twoSiteMass p.val (C.emission μ) = twoSiteMass q.val (C.emission μ)) : p = q := by
  apply Subtype.ext
  exact landmark_rates p.val q.val (C.emission μ)
    (fun i => (C.landmark i).val.1) (fun i => (C.landmark i).val.2) a μ.val hk
    μ.property.2 μ.property.1 p.property
    (fun i b => lengthProfile S C.history (C.landmark i) (C.labels b)) C.near
    (fun i b => C.path μ b (C.landmark i)) C.short C.long C.prior
    (fun s t => congrFun (congrFun h s) t)

theorem common_site (D : K → Channel S a) {θ φ : Parameters D} (h : adjacentLaw D θ = adjacentLaw D φ) :
    siteLaw (D θ.1) θ.2.1 = siteLaw (D φ.1) φ.2.1 := by
  funext s
  rw [← second_site D θ, ← second_site D φ, h]

/-- `thm:fibre` Each supplied channel supports at most one parameter choice per adjacent law. -/
theorem fixed_fibre (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (θ φ : Parameters D) (h : adjacentLaw D θ = adjacentLaw D φ) (hk' : θ.1 = φ.1) :
    θ = φ := by
  have hs := common_site D h
  rcases θ with ⟨i,μ,p⟩
  rcases φ with ⟨j,ν,q⟩
  change i = j at hk'
  subst j
  have hμ : μ = ν := known_channel_mutation hk (D i) μ ν hs
  subst ν
  have hp : p = q := known_channel_switches hk (D i) μ p q h
  subst q
  rfl

/-- `thm:fibre` A finite family of channels has finite observational fibres. -/
theorem finite_fibre [Finite K] (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (B : (X → A) → (X → A) → ℝ) :
    {θ : Parameters D | adjacentLaw D θ = B}.Finite := by
  apply Set.Finite.of_injOn (f := fun θ : Parameters D => θ.1)
    (fun _ _ => Set.mem_univ _) _ Set.finite_univ
  intro θ hθ φ hφ
  exact fixed_fibre hk D θ φ (Eq.trans hθ (Eq.symm hφ))

/-- `thm:fibre` Outside the exceptional set the adjacent law identifies the channel and all parameters. -/
theorem generic_parameters (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (n : ℕ) (hd : familyValid D pick n) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧
      ∀ θ φ : Parameters D, 1 - Fintype.card A * θ.2.1.val ∉ E →
        adjacentLaw D θ = adjacentLaw D φ → θ = φ := by
  obtain ⟨E,hE,hA,he⟩ := joint_mutation pick S n a hk
  refine ⟨E,hE,hA,?_⟩
  intro θ φ hz h
  apply fixed_fibre hk D θ φ h
  apply hd.1
  obtain ⟨wn,hw,ow⟩ := hd.2 θ.1
  obtain ⟨vn,hv,ov⟩ := hd.2 φ.1
  refine (he _ _ θ.2.1.property.1 θ.2.1.property.2 φ.2.1.property.1 φ.2.1.property.2
    hz _ _ wn vn ow ov hw hv (D θ.1).fixedPath (D φ.1).fixedPath ?_).2
  intro x hx y hy hxy
  let i : ActivePair S := ⟨(x,y),hx,hy,hxy⟩
  have hh := site_pair (D θ.1) θ.2.1 i
  rw [common_site D h] at hh
  exact hh.symm.trans (site_pair (D φ.1) φ.2.1 i)

end IndependentSwitching
