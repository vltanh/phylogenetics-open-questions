module
public import DependentQuartets.Sites
public import DependentQuartets.OneModule
public import DependentQuartets.Witness
public import DependentQuartets.Classical
public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem ordinary_cap (p : ℝ) : p*(1-p) ≤ 1/4 := by
  nlinarith [sq_nonneg (p-1/2)]

theorem four_blocks (u : ℝ) (hu : 0 ≤ u) (hc : u ≤ 1/4) :
    4*u^2 ≤ u ∧ 3*(4*u^2) ≤ 2*u*(2-u) := by
  constructor
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hc)]
  · nlinarith [mul_nonneg hu (sub_nonneg.mpr hc)]

theorem site_bounds (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (edge : Fin 5 → ℝ)
    (he : ∀ i, edge i ∈ Set.Icc (0:ℝ) 1) :
    eventMass (quartet p edge) wrong ≤ p*(1-p) ∧
    3*eventMass (quartet p edge) wrong ≤ eventMass (quartet p edge) varies := by
  exact actual_site_bounds p hp edge he

theorem witness_masses (mode : Sampling) (q : ℝ) (hq : 0 ≤ q) (hc : q ≤ cap mode) :
    eventMass (witnessLaw mode q) wrong=q ∧
    eventMass (witnessLaw mode q) (fun x => decide (evidence x = .truth ∨ evidence x = .wrongB))=0 ∧
    (∑ x : Pattern, witnessLaw mode q x)=1 := by
  exact witness_masses_concrete mode q hq hc

theorem event_domination (t a b k : ℕ) (h : t+k ≤ max a b) : k ≤ a+b := by
  omega

theorem interpolate_mean (a c μ : ℝ) (ha : a ≤ μ) (hc : μ ≤ c) (h : a < c) :
    let θ := (μ-a)/(c-a)
    θ ∈ Set.Icc (0:ℝ) 1 ∧ (1-θ)*a+θ*c=μ := by
  have hpos : 0 < c-a := sub_pos.mpr h
  dsimp
  constructor
  · exact ⟨div_nonneg (sub_nonneg.mpr ha) hpos.le, (div_le_one hpos).2 (by linarith)⟩
  · field_simp; ring

theorem sharp_module_test (mode : Sampling) (bs : List Block) (k : ℕ) (hk : 1 ≤ k)
    (caps : ∀ B ∈ bs, B.q ≤ cap mode) :
    (∀ X : Experiment bs, admissible X → rejection k X 0 0 0 ≤ bellman k bs 0) ∧
    ∃ X : Experiment bs, fixedMarginal mode X ∧ admissible X ∧ rejection k X 0 0 0 = bellman k bs 0 := by
  exact ⟨fun X ad => adaptive_upper k X ad 0 0 0 0 (by omega),
    adaptive_attainment mode k bs caps 0⟩

theorem classical_calibration (mode : Sampling) (bs : List Block) (k : ℕ) (hk : 1 ≤ k)
    (caps : ∀ B ∈ bs, B.q ≤ cap mode) :
    (∀ X : Experiment bs, dominated X → rejection k X 0 0 0 ≤ independentTail k bs 0) ∧
    ∃ X : Experiment bs, dominated X ∧ fixedMarginal mode X ∧
      rejection k X 0 0 0 = independentTail k bs 0 := by
  exact ⟨fun X dom => dominated_upper k X dom 0 0 0 0 (by omega),
    classical_attainment mode k bs caps 0⟩

theorem neighboring_dependence (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    neighborJoint q=q^2+q^2*(1-q)^2/2 ∧ q^2<neighborJoint q := by
  have eq : neighborJoint q=q^2+q^2*(1-q)^2/2 := by unfold neighborJoint; ring
  refine ⟨eq, ?_⟩
  rw [eq]
  have h' : 0 < 1-q := by linarith
  nlinarith [mul_pos (sq_pos_of_pos hq) (sq_pos_of_pos h')]

theorem one_module (B : Block) (k : ℕ) (hk : 1≤k) (hb : k≤B.b) :
    bellman k [B] 0 = min 1 (B.b*B.q/k) := by
  simpa only [bellman,Nat.zero_add] using threshold_hull B k hk hb
end DependentQuartets
