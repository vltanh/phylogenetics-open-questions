module

public import StarMoments.Sites
public import StarMoments.Polytope

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem mixture_fourier {ι : Type*} [Fintype ι] (w : ι → ℝ) (θ : ι → Fin n → ℝ)
    (A : Subsets n) :
    fourier (fun z => ∑ i, w i * starTable (θ i) z) A =
      ∑ i, w i * fourier (starTable (θ i)) A := by
  simp only [fourier,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- `prop:model` The closed model consists of probability laws. -/
theorem closed_law {p : Table n} (hp : closedCFN p) : law p := by
  obtain ⟨r,w,θ,hw,ht,ha,he⟩ := hp
  constructor
  · intro z
    rw [he]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ((site_law (ha i)).1 z))
  · simp only [he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,(site_law (ha _)).2,mul_one,ht]

/-- `prop:model` The endpoint hull and finite CFN mixtures coincide. -/
theorem closed_iff_star (p : Table n) : closedCFN p ↔ InStar n (fourier p) := by
  rw [star_weights]
  constructor
  · rintro ⟨r,w,θ,hw,ht,ha,he⟩
    let v (S : Subsets n) := ∑ i, w i * bernoulli (θ i) S
    refine ⟨v,?_,?_,?_⟩
    · exact fun S => Finset.sum_nonneg (fun i _ =>
        mul_nonneg (hw i) (bernoulli_nonneg (ha i) S))
    · unfold v
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,bernoulli_total,mul_one,ht]
    · funext A
      rw [funext he,mixture_fourier]
      simp only [bernoulli_table,endpointSum,v,Finset.sum_mul,mul_assoc,Finset.mul_sum]
      rw [Finset.sum_comm]
  · rintro ⟨w,hw,ht,he⟩
    let e := Fintype.equivFin (Subsets n)
    refine ⟨_,fun i => w (e.symm i),fun i => endpoint (e.symm i),
      fun i => hw _,(e.symm.sum_comp w).trans ht,?_,?_⟩
    · intro i j
      dsimp only [endpoint]
      split <;> norm_num
    · have h : p = fun z => ∑ S, w S * starTable (endpoint S) z := by
        apply fourier_injective
        funext A
        rw [he,mixture_fourier]
        simp only [endpoint_transform,endpointSum]
      intro z
      exact (congrFun h z).trans (e.symm.sum_comp (fun S => w S * starTable (endpoint S) z)).symm

/-- `thm:full` The same inequalities test the actual site-pattern table. -/
theorem closed_iff_halfspaces (p : Table n) :
    closedCFN p ↔ fullHalfspaces (fourier p) :=
  (closed_iff_star p).trans (full_iff_halfspaces _)

end StarMoments
