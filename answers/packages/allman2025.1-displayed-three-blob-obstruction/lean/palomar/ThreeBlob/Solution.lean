module

public import ThreeBlob.Main

@[expose] public section

noncomputable section

namespace ThreeBlobChallenge

open ThreeBlob

theorem concrete_binary_network : BinaryDAGCertificate := by
  exact ThreeBlob.concrete_binary_network

theorem concrete_three_blob : ThreeBlobCertificate := by
  exact ThreeBlob.concrete_three_blob

theorem actual_switching_edges (z : Bool) :
    (switchingTree z).edges = switchingEdges z := by
  exact ThreeBlob.actual_switching_edges z

theorem switching_reduction (z : Bool) : (switchingTree z).reduce = commonTree := by
  exact ThreeBlob.switching_reduction z

theorem triangle_law_eq_atom {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) : triangleLaw g f = atomLaw (commonTree.graft f) := by
  exact ThreeBlob.triangle_law_eq_atom g f

theorem mixture_contraction {ι α : Type*} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (g : ι → ℝ) (f : ι → Sample → ThreeBlob.Tree α) :
    mixture w (fun i => triangleLaw (g i) (f i)) =
      mixture w (fun i => atomLaw (commonTree.graft (f i))) := by
  exact ThreeBlob.mixture_contraction w g f

theorem no_topological_detector {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) :
    ¬ ∃ detector : (ThreeBlob.Tree α → ℝ) → Bool,
      detector (atomLaw (commonTree.graft f)) = false ∧
      detector (triangleLaw g f) = true := by
  exact ThreeBlob.no_topological_detector g f

theorem three_port_cut_absorption (C : Finset PortCut) (hC : ProperLocalCuts C) :
    tripodCuts ∪ C = tripodCuts := by
  exact ThreeBlob.three_port_cut_absorption C hC

theorem tripod_arm_recovery (a b c : ℝ) :
    tripodArms (a + b) (a + c) (b + c) = (a,b,c) := by
  exact ThreeBlob.tripod_arm_recovery a b c

theorem metric_covariance_formula (g a b t : ℝ) :
    metricCov g a b t = -(g * (1-g) * t^2) := by
  exact ThreeBlob.metric_covariance_formula g a b t

theorem metric_covariance_negative (g a b t : ℝ) (hg₀ : 0 < g)
    (hg₁ : g < 1) (ht : 0 < t) : metricCov g a b t < 0 := by
  exact ThreeBlob.metric_covariance_negative g a b t hg₀ hg₁ ht

theorem metric_covariance_zero_iff (g a b t : ℝ) :
    metricCov g a b t = 0 ↔ g = 0 ∨ g = 1 ∨ t = 0 := by
  exact ThreeBlob.metric_covariance_zero_iff g a b t

theorem decorated_covariance_formula {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t = covariance w x y - g * (1-g) * t^2 := by
  exact ThreeBlob.decorated_covariance_formula w x y hw g t

theorem decorated_independent_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) (g t : ℝ) :
    decoratedCov (productWeight w v) (fun p => x p.1) (fun p => y p.2) g t =
      -(g * (1-g) * t^2) := by
  exact ThreeBlob.decorated_independent_covariance w v x y hw hv g t

theorem decorated_covariance_negative_iff {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t < 0 ↔ covariance w x y < g * (1-g) * t^2 := by
  exact ThreeBlob.decorated_covariance_negative_iff w x y hw g t

theorem switching_covariance_polynomial {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (cA cB : (H → Bool) → E → ℝ) (g : H → ℝ) (l : E → ℝ) :
    MvPolynomial.eval (Sum.elim g l) (switchingCovariancePoly cA cB) =
      covariance (switchingWeight g) (armLength cA l) (armLength cB l) := by
  exact ThreeBlob.switching_covariance_polynomial cA cB g l

theorem polynomial_exception_proper {σ : Type*} (P : Fin 3 → MvPolynomial σ ℝ)
    (i : Fin 3) (a : σ → ℝ) (g t : ℝ) (hg₀ : 0 < g) (hg₁ : g < 1) (ht : 0 < t)
    (hw : MvPolynomial.eval a (P i) = -(g * (1-g) * t^2)) :
    P i ≠ 0 ∧ ∃ b : σ → ℝ, ¬ ∀ j : Fin 3, MvPolynomial.eval b (P j) = 0 := by
  exact ThreeBlob.polynomial_exception_proper P i a g t hg₀ hg₁ ht hw

end ThreeBlobChallenge
