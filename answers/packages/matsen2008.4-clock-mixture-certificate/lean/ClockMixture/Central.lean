import ClockMixture.Model

namespace ClockMixture

theorem central_positive (s : Shape) {a b u v h : ℝ} (hd : CentralDomain a b u v h) :
    Positive (centralEdges s a b u v h) := by
  rcases hd with ⟨hh,hhu,hua,ha1,hhv,hvb,hb1⟩
  have hu : 0 < u := lt_trans hh hhu
  have hv : 0 < v := lt_trans hh hhv
  have ha : 0 < a := lt_trans hu hua
  have hb : 0 < b := lt_trans hv hvb
  have hu1 : u < 1 := lt_trans hua ha1
  have hv1 : v < 1 := lt_trans hvb hb1
  have huv : 0 < u*v := mul_pos hu hv
  have hsq : h^2 < u*v := by
    calc h^2=h*h := by ring
         _ < u*h := mul_lt_mul_of_pos_right hhu hh
         _ < u*v := mul_lt_mul_of_pos_left hhv hu
  refine ⟨?_,div_pos hu ha,(div_lt_one ha).mpr hua,
    div_pos (pow_pos hh 2) huv,(div_lt_one huv).mpr hsq,
    div_pos hv hb,(div_lt_one hb).mpr hvb⟩
  intro i
  rcases s with ⟨sl,sr⟩
  cases sl <;> cases sr <;> fin_cases i <;>
    simp [centralEdges,ha,hb,hu,hv,ha1,hb1,hu1,hv1]

lemma central_left (s : Shape) (a b u v h : ℝ) (ha : a≠0) (hb : b≠0)
    (hu : u≠0) (hv : v≠0) :
    leftVec s (centralEdges s a b u v h)=
      if s.left then pulse1 (u^2) (a^2-u^2) else pulse0 (u^2) (a^2-u^2) := by
  rcases s with ⟨sl,sr⟩
  funext i
  fin_cases i <;> cases sl <;> cases sr <;>
    norm_num [leftVec,leftPair,centralEdges,moment,parity,leftCut,rightCut,middleCut,
      pulse0,pulse1,Finset.prod_insert,Finset.prod_singleton] <;>
    field_simp [ha,hb,hu,hv] <;> ring

lemma central_right (s : Shape) (a b u v h : ℝ) (ha : a≠0) (hb : b≠0)
    (hu : u≠0) (hv : v≠0) :
    rightVec s (centralEdges s a b u v h)=
      if s.right then pulse1 (v^2) (b^2-v^2) else pulse0 (v^2) (b^2-v^2) := by
  rcases s with ⟨sl,sr⟩
  funext i
  fin_cases i <;> cases sl <;> cases sr <;>
    norm_num [rightVec,rightPair,centralEdges,moment,parity,leftCut,rightCut,middleCut,
      pulse0,pulse1,Finset.prod_insert,Finset.prod_singleton] <;>
    field_simp [ha,hb,hu,hv] <;> ring

lemma central_cross (s : Shape) (a b u v h : ℝ) (ha : a≠0) (hb : b≠0)
    (hu : u≠0) (hv : v≠0) : cross s (centralEdges s a b u v h)=h^2 := by
  rcases s with ⟨sl,sr⟩
  cases sl <;> cases sr <;>
    norm_num [cross,pair,centralEdges,moment,parity,leftCut,rightCut,middleCut,
      Finset.prod_insert,Finset.prod_singleton] <;> field_simp [ha,hb,hu,hv] <;> ring

/-- Exact observable formulas from the actual nine-edge Fourier map. -/
theorem central_moments (s : Shape) {a b u v h : ℝ} (hd : CentralDomain a b u v h) :
    leftVec s (centralEdges s a b u v h)=
      (if s.left then pulse1 (u^2) (a^2-u^2) else pulse0 (u^2) (a^2-u^2)) ∧
    rightVec s (centralEdges s a b u v h)=
      (if s.right then pulse1 (v^2) (b^2-v^2) else pulse0 (v^2) (b^2-v^2)) ∧
    cross s (centralEdges s a b u v h)=h^2 := by
  rcases hd with ⟨hh,hhu,hua,ha1,hhv,hvb,hb1⟩
  have hu := ne_of_gt (lt_trans hh hhu)
  have hv := ne_of_gt (lt_trans hh hhv)
  have ha := ne_of_gt (lt_trans (lt_trans hh hhu) hua)
  have hb := ne_of_gt (lt_trans (lt_trans hh hhv) hvb)
  exact ⟨central_left _ _ _ _ _ _ ha hb hu hv,
    central_right _ _ _ _ _ _ ha hb hu hv,central_cross _ _ _ _ _ _ ha hb hu hv⟩

/-- Every positive central-root mixture on the original pair passes the certificate. -/
theorem central_certificate (w a b u v h a' b' u' v' h' : ℝ)
    (hw : 0 < w) (hw' : w < 1) (hd : CentralDomain a b u v h)
    (hd' : CentralDomain a' b' u' v' h') :
    Certificate
      (dataL w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h'))
      (dataR w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h'))
      (dataM w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h'))
      (dataZ w original0 original1 (centralEdges original0 a b u v h)
        (centralEdges original1 a' b' u' v' h')) := by
  have hm := central_moments original0 hd
  have hm' := central_moments original1 hd'
  simp [original0] at hm
  simp [original1] at hm'
  rw [dataM_factor]
  dsimp [dataL,dataR,dataZ,original0,original1]
  rw [hm.1,hm.2.1,hm.2.2,hm'.1,hm'.2.1,hm'.2.2]
  rcases hd with ⟨hh,hhu,hua,ha1,hhv,hvb,hb1⟩
  rcases hd' with ⟨hh',hhu',hua',ha1',hhv',hvb',hb1'⟩
  have hu : 0 < u := lt_trans hh hhu
  have hv : 0 < v := lt_trans hh hhv
  have hu' : 0 < u' := lt_trans hh' hhu'
  have hv' : 0 < v' := lt_trans hh' hhv'
  apply source_certificate _ _ _ _ _ _ _ _ _ _ _ hw hw'
  · exact square_gap hu hua
  · exact square_gap hu' hua'
  · exact square_gap hv hvb
  · exact square_gap hv' hvb'
  · have := square_gap hh hhu; linarith
  · have := square_gap hh' hhu'; linarith
  · have := square_gap hh hhv; linarith
  · have := square_gap hh' hhv'; linarith

end ClockMixture
