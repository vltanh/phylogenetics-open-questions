import MLRegions.Connectivity

/-!
The generator uses independent finite random choices followed
by any fixed deterministic observation map. A rooted finite-state Markov tree
has this form by pre-sampling the root and each edge's response to each possible
parent state. The observation map evaluates these responses down the tree.
-/
namespace MLRegions
open scoped BigOperators
noncomputable section
universe u v w
variable {E : Type u} {G : Type v} {O : Type w}
  [Fintype E] [Fintype G] [Fintype O]

def productDomain : Set (E → G → ℝ) := {θ | ∀ e, Probability (θ e)}

def emitted (observe : (E → G) → O) (θ : E → G → ℝ) : O → ℝ := by
  classical
  exact fun o => ∑ a : E → G, if observe a = o then ∏ e, θ e (a e) else 0

theorem emitted_probability (observe : (E → G) → O) (θ : E → G → ℝ)
    (hθ : θ ∈ productDomain) : Probability (emitted observe θ) := by
  classical
  constructor
  · intro o
    unfold emitted
    apply Finset.sum_nonneg
    intro a ha
    split_ifs
    · exact Finset.prod_nonneg (fun e _ => (hθ e).1 (a e))
    · exact le_rfl
  · unfold emitted
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Fintype.prod_sum]
    simp only [show ∀ e, (∑ g, θ e g) = 1 from fun e => (hθ e).2,
      Finset.prod_const_one]

omit [Fintype O] in
theorem emitted_continuous (observe : (E → G) → O) : Continuous (emitted observe) := by
  classical
  unfold emitted
  apply continuous_pi
  intro o
  apply continuous_finsetSum
  intro a _
  by_cases ha : observe a = o <;> simp only [ha, ↓reduceIte] <;> fun_prop

omit [Fintype E] in
theorem productDomain_path_connected [Nonempty G] :
    IsPathConnected (productDomain : Set (E → G → ℝ)) := by
  classical
  let g₀ : G := Classical.choice inferInstance
  let θ₀ : E → G → ℝ := fun _ g => if g = g₀ then 1 else 0
  have h₀ : θ₀ ∈ productDomain := by
    intro e
    constructor
    · intro g
      dsimp only [θ₀]
      split_ifs <;> norm_num
    · simp [θ₀]
  refine ⟨θ₀, h₀, ?_⟩
  intro θ hθ
  let f : ℝ → E → G → ℝ := fun t e => mix (θ₀ e) (θ e) t
  have hf : Continuous f := by
    apply continuous_pi
    intro e
    apply continuous_pi
    intro g
    simp only [f, mix]
    fun_prop
  apply JoinedIn.ofLine hf.continuousOn
    (by funext e g; simp [f]) (by funext e g; simp [f])
  rintro z ⟨t, ht, rfl⟩ e
  exact mix_probability (θ₀ e) (θ e) (h₀ e) (hθ e) ht.1 ht.2

/-- Every topology represented by a finite generator has a connected ML region
    against an arbitrary larger model, without assuming parameter identifiability. -/
theorem finite_generator_region [Nonempty G] (observe : (E → G) → O)
    {M : Set (O → ℝ)} (hM : ValidModel M)
    (hsub : emitted observe '' productDomain ⊆ M) :
    IsPathConnected (Region M (emitted observe '' productDomain)) := by
  apply region_path_connected hM hsub
  exact productDomain_path_connected.image (emitted_continuous observe)

/-- A restricted family such as a clock or continuous-time model needs only a
    path-connected parameter domain and continuous normalized random-choice laws. -/
theorem restricted_generator_region {Θ : Type*} [TopologicalSpace Θ]
    (observe : (E → G) → O) {D : Set Θ} (hD : IsPathConnected D)
    (parameters : Θ → E → G → ℝ) (hpar : ContinuousOn parameters D)
    (_hnorm : ∀ θ ∈ D, parameters θ ∈ productDomain)
    {M : Set (O → ℝ)} (hM : ValidModel M)
    (hsub : ∀ θ ∈ D, emitted observe (parameters θ) ∈ M) :
    IsPathConnected (Region M ((emitted observe ∘ parameters) '' D)) := by
  apply parameterized_region_path_connected hM hD (emitted observe ∘ parameters)
    ((emitted_continuous observe).continuousOn.comp hpar
      (fun θ hθ => Set.mem_univ _))
  exact hsub

end
end MLRegions
