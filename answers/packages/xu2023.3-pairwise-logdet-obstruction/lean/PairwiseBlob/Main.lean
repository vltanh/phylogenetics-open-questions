module

public import PairwiseBlob.Algebra

@[expose] public section

namespace PairwiseBlob

/-- Theorem 6.1: the failure region is open in all nine reduced source parameters. -/
theorem collision_region_open : IsOpen collisionRegion := by
  have hv : IsOpen {θ : Parameters | admissible θ} := by
    unfold admissible
    simp only [Set.setOf_forall,Set.setOf_and]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hF : IsOpen {θ : Parameters | θ 0 < fProd θ} :=
    isOpen_lt (by fun_prop) (by unfold fProd fB fC armB armC; fun_prop)
  have ha : IsOpen {θ : Parameters | (θ 5)^2*fProd θ < θ 0} :=
    isOpen_lt (by unfold fProd fB fC armB armC; fun_prop) (by fun_prop)
  have hb : IsOpen {θ : Parameters | (θ 6)^2*(fB θ)^2*(2*fProd θ-θ 0) < fProd θ} :=
    isOpen_lt (by unfold fProd fB fC armB armC; fun_prop)
      (by unfold fProd fB fC armB armC; fun_prop)
  have hc : IsOpen {θ : Parameters | (θ 7)^2*(fC θ)^2*(2*fProd θ-θ 0) < fProd θ} :=
    isOpen_lt (by unfold fProd fB fC armB armC; fun_prop)
      (by unfold fProd fB fC armB armC; fun_prop)
  have hd : IsOpen {θ : Parameters | 4*(θ 8)^2*(2*fProd θ-θ 0) < fProd θ} :=
    isOpen_lt (by unfold fProd fB fC armB armC; fun_prop)
      (by unfold fProd fB fC armB armC; fun_prop)
  exact hv.inter (hF.inter (ha.inter (hb.inter (hc.inter hd))))

/-- Theorem 6.2: a strictly positive rational point lies in that open region. -/
theorem witness_in_region : witness ∈ collisionRegion := by
  constructor
  · intro i
    fin_cases i <;> norm_num [witness]
  · norm_num [witness,fProd,fB,fC,armB,armC]

/-- Theorem 6.3: each point of the open region gives an interior four-cycle collision. -/
theorem open_region_collision (θ : Parameters) (hθ : θ ∈ collisionRegion) :
    ∃ q u : ℝ,
      0 < q ∧ q < 1 ∧ 0 < u ∧
      (0 < θ 5*u ∧ θ 5*u < 1) ∧
      (0 < θ 6*fB θ/(q*u) ∧ θ 6*fB θ/(q*u) < 1) ∧
      (0 < θ 7*fC θ/(q*u) ∧ θ 7*fC θ/(q*u) < 1) ∧
      (0 < 2*θ 8/(q*u) ∧ 2*θ 8/(q*u) < 1) ∧
      cycleKernel q q (1/2) (1/2) (1/2) (θ 5*u)
        (θ 6*fB θ/(q*u)) (θ 7*fC θ/(q*u)) (2*θ 8/(q*u)) =
        triangleKernel (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5) (θ 6) (θ 7) (θ 8) ∧
      cycleFourth q q (1/2) (1/2) (1/2) (θ 5*u)
        (θ 6*fB θ/(q*u)) (θ 7*fC θ/(q*u)) (2*θ 8/(q*u)) -
        triangleFourth (θ 0) (θ 5) (θ 6) (θ 7) (θ 8) =
          2*(θ 5)*(θ 6)*(θ 7)*(θ 8)*(fProd θ-θ 0) ∧
      0 < 2*(θ 5)*(θ 6)*(θ 7)*(θ 8)*(fProd θ-θ 0) := by
  rcases hθ with ⟨hv,hF,haB,hbB,hcB,hdB⟩
  have hk : 0 < θ 0 := (hv 0).1
  have hfb : 0 < fB θ := by
    unfold fB armB
    have h0 := (hv 0).1
    have h1 := (hv 1).1
    have h2 := (hv 2).1
    have h3 := (hv 3).1
    have h4 := (hv 4).1
    have h4' : 0 < 1-θ 4 := sub_pos.mpr (hv 4).2
    positivity
  have hfc : 0 < fC θ := by
    unfold fC armC
    have h0 := (hv 0).1
    have h1 := (hv 1).1
    have h2 := (hv 2).1
    have h3 := (hv 3).1
    have h4 := (hv 4).1
    have h4' : 0 < 1-θ 4 := sub_pos.mpr (hv 4).2
    positivity
  let q := shapeQ (θ 0) (fProd θ)
  let u := shapeU (θ 0) (fProd θ)
  rcases shape_parameters (θ 0) (fProd θ) hk hF with ⟨hu,hq,hq1,hu2,hs,hqu⟩
  have hp := pendant_bounds (θ 0) (fProd θ) (fB θ) (fC θ) q u
    (θ 5) (θ 6) (θ 7) (θ 8) hk hF hfb hfc hq hu hu2 hqu
    (hv 5).1 (hv 6).1 (hv 7).1 (hv 8).1 haB hbB hcB hdB
  have hfg : u^2*(θ 0) = fB θ*fC θ := hu2
  have heq := balanced_collision (θ 0) (fB θ) (fC θ) q u (1/2)
    (θ 5) (θ 6) (θ 7) (θ 8) (ne_of_gt hq) (ne_of_gt hu) (by norm_num) hfg hs
  have hgap := fourth_order_gap (θ 0) (fB θ) (fC θ) q u (1/2)
    (θ 5) (θ 6) (θ 7) (θ 8) (ne_of_gt hq) (ne_of_gt hu) (by norm_num) hfg hs
  have hlast : θ 8/(q*(1/2)*u) = 2*θ 8/(q*u) := by
    field_simp [ne_of_gt hq,ne_of_gt hu]
    <;> ring
  rw [hlast] at heq hgap
  have hpos : 0 < 2*(θ 5)*(θ 6)*(θ 7)*(θ 8)*(fProd θ-θ 0) := by
    have h5 := (hv 5).1
    have h6 := (hv 6).1
    have h7 := (hv 7).1
    have h8 := (hv 8).1
    have hF' : 0 < fProd θ-θ 0 := sub_pos.mpr hF
    positivity
  exact ⟨q,u,hq,hq1,hu,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,heq,hgap,hpos⟩

/-- Theorem 6.4: the rational instance is equal pair by pair. -/
theorem exact_rational_collision :
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      triangleKernel (1/196) (4/5) (4/5) (175/197) (1/2) (1/20) (1/2) (1/2) (5/56) ∧
    cycleKernel (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) =
      ![1/112,1/112,1/224,1/784,25/1568,25/1568] ∧
    cycleFourth (1/7) (1/7) (1/2) (1/2) (1/2) (1/4) (1/4) (1/4) (1/4) = 1/3584 ∧
    triangleFourth (1/196) (1/20) (1/2) (1/2) (5/56) = 1/175616 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [cycleKernel,triangleKernel,triangleReduced,armB,armC]
  · funext i
    fin_cases i <;> norm_num [cycleKernel]
  · norm_num [cycleFourth]
  · norm_num [triangleFourth]

end PairwiseBlob
