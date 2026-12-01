import CherryBounds.Defs

namespace CherryBounds
noncomputable section
open Finset
universe u v w

variable {G : Type u} {Ω : Type v} {R : Type w}
variable [AddCommGroup G] [Fintype G] [Fintype Ω] [Fintype R]
variable [DecidableEq G] [DecidableEq R]

theorem edge_assignment_probability {E : Type*} [Fintype E] [DecidableEq E]
    (K : E → G → ℝ) (hK : ∀ e, IsProbability (K e)) :
    IsProbability (edgeAssignmentMass K) := by
  constructor
  · intro z
    exact prod_nonneg (fun e he => (hK e).1 (z e))
  · unfold edgeAssignmentMass
    rw [← Fintype.prod_sum]
    simp_rw [show ∀ e, (∑ g, K e g) = 1 from fun e => (hK e).2]
    simp

theorem dna_exponent_two (g : DNA) : g+g=0 := by
  exact CharTwo.add_self_eq_zero g

theorem kimura_probability (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) : IsProbability (kimuraKernel a b c d) := by
  constructor
  · intro g
    unfold kimuraKernel
    split_ifs <;> assumption
  · have hu : (univ : Finset DNA) = {(0,0), (0,1), (1,0), (1,1)} := by decide
    simpa [hu, kimuraKernel, add_assoc, add_left_comm, add_comm] using hs

theorem jc_probability (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbability (jcKernel θ) := by
  unfold jcKernel
  apply kimura_probability
  · positivity
  · linarith
  · linarith
  · linarith
  · ring

theorem k2p_probability (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+2*c=1) :
    IsProbability (k2pKernel a b c) := by
  exact kimura_probability a b c c ha hb hc hc (by linarith)

theorem translate_involutive (d : G) (hd : d + d = 0) :
    Function.Involutive (translate d) := by
  intro g
  change g + d + d = g
  rw [add_assoc, hd, add_zero]

theorem generative_eq_pruning (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) (g : G) :
    generativeMass K w parent outside d r g = siteMass K w parent outside d r g := by
  unfold generativeMass siteMass
  apply sum_congr rfl
  intro ω hω
  by_cases hr : outside ω = r
  · simp [hr, ite_and]
  · simp [hr]

theorem pair_nonnegative {K : G → ℝ} (hK : ∀ g, 0 ≤ K g) (d : G) :
    0 ≤ pairMass K d := by
  exact sum_nonneg fun g hg => mul_nonneg (hK g) (hK (g+d))

theorem pair_probability {K : G → ℝ} (hK : IsProbability K) :
    IsProbability (pairMass K) := by
  refine ⟨pair_nonnegative hK.1, ?_⟩
  unfold pairMass
  rw [sum_comm]
  have ht : ∀ u : G, ∑ d, K (u+d) = 1 := by
    intro u
    calc
      (∑ d, K (u+d)) = ∑ d, K d := by
        simpa [translate, add_comm] using Equiv.sum_comp (translate u) K
      _ = 1 := hK.2
  simp_rw [← mul_sum, ht, mul_one]
  exact hK.2

theorem autocorrelation_gap (K : G → ℝ) (d : G) :
    ∑ g, (K g - K (g+d))^2 = 2 * (pairMass K 0 - pairMass K d) := by
  have hs : (∑ g, K (g+d)^2) = ∑ g, K g^2 :=
    Equiv.sum_comp (translate d) (fun g => K g^2)
  have he : (∑ g, (K g-K (g+d))^2) =
      (∑ g, K g^2) - 2*(∑ g, K g*K (g+d)) + ∑ g, K (g+d)^2 := by
    simp_rw [show ∀ a b : ℝ, (a-b)^2 = a^2-2*(a*b)+b^2 by
      intro a b; ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [he, hs]
  simp only [pairMass, add_zero]
  have hsq : (∑ g, K g*K g) = ∑ g, K g^2 := by
    apply sum_congr rfl
    intro g hg
    ring
  rw [hsq]
  ring

theorem pair_root_dominates {K : G → ℝ} (hK : IsProbability K) :
    RootDominates (0:G) (pairMass K) := by
  refine ⟨pair_probability hK, ?_⟩
  intro d
  have hs : 0 ≤ ∑ g, (K g-K (g+d))^2 :=
    sum_nonneg fun g hg => sq_nonneg _
  rw [autocorrelation_gap] at hs
  linarith

theorem outside_probability {w : Ω → ℝ} (hw : IsProbability w)
    (outside : Ω → R) : IsProbability (outsideMass w outside) := by
  constructor
  · intro r
    apply sum_nonneg
    intro ω hω
    split_ifs
    · exact hw.1 ω
    · exact le_rfl
  · unfold outsideMass
    rw [sum_comm]
    simpa using hw.2

theorem site_nonnegative {K : G → ℝ} {w : Ω → ℝ}
    (hK : ∀ g, 0 ≤ K g) (hw : ∀ ω, 0 ≤ w ω)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) (g : G) :
    0 ≤ siteMass K w parent outside d r g := by
  apply sum_nonneg
  intro ω hω
  split_ifs
  · exact mul_nonneg (mul_nonneg (hw ω) (hK _)) (hK _)
  · exact le_rfl

/-- Independence of the cherry difference and the outside relative pattern,
derived from the actual two-edge finite sum. -/
theorem cell_mass (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (r : R) :
    ∑ g, siteMass K w parent outside d r g =
      pairMass K d * outsideMass w outside r := by
  unfold siteMass outsideMass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro ω hω
  by_cases hr : outside ω = r
  · simp only [if_pos hr]
    have hs : (∑ g, K (g-parent ω)*K (g-parent ω+d)) = pairMass K d := by
      simpa [translate, sub_eq_add_neg, pairMass] using
        Equiv.sum_comp (translate (-parent ω)) (fun g => K g*K (g+d))
    simp_rw [mul_assoc]
    rw [← mul_sum, hs]
    ring
  · simp [hr]

/-- The equal-arm swap symmetry, specialized to an element of order at most two. -/
theorem cell_swap (K : G → ℝ) (w : Ω → ℝ)
    (parent : Ω → G) (outside : Ω → R) (d : G) (hd : d+d=0)
    (r : R) (g : G) :
    siteMass K w parent outside d r (g+d) = siteMass K w parent outside d r g := by
  unfold siteMass
  apply sum_congr rfl
  intro ω hω
  have h1 : g+d-parent ω = g-parent ω+d := by abel
  have h2 : g+d-parent ω+d = g-parent ω := by
    calc
      g+d-parent ω+d = g-parent ω+(d+d) := by abel
      _ = g-parent ω := by rw [hd, add_zero]
  by_cases hr : outside ω = r
  · simp only [if_pos hr]
    rw [h2, h1]
    ring
  · simp [hr]

theorem site_total {K : G → ℝ} {w : Ω → ℝ}
    (hK : IsProbability K) (hw : IsProbability w)
    (parent : Ω → G) (outside : Ω → R) :
    ∑ d, ∑ r, ∑ g, siteMass K w parent outside d r g = 1 := by
  simp_rw [cell_mass, ← mul_sum, (outside_probability hw outside).2, mul_one]
  exact (pair_probability hK).2

end
end CherryBounds
