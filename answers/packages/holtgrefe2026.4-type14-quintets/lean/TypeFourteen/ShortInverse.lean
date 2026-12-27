module

public import TypeFourteen.Short

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


set_option maxHeartbeats 850000 in
theorem homogeneous_signals (P : Quintet) (hn : P.near = 0)
    (hf : P.far = 2) (he : homogeneous P) :
    let T := smallData P
    let z := P.z 0
    UGap T = z^2*P.X*(1-P.k) ∧
    VGap T = (1-z)^2*P.Y*(1-P.h) ∧
    delta T 0 - delta T 1 = (1-z)*(1-P.x)*UGap T ∧
    delta T 1 - delta T 2 = z*(1-P.x)*VGap T ∧
    T.first 0 - T.first 1 = z^3*(1-P.k)+(1-z)*UGap T ∧
    T.second 2 - T.second 1 = (1-z)^3*(1-P.h)+z*VGap T := by
  dsimp only
  rw [tied_delta P 0 1 (he _ _), tied_delta P 1 2 (he _ _)]
  simp [UGap,VGap, smallData, pairCF, cf, addBackground, solo, nextIdx, lastIdx,
    leftMass, rightMass, Fin.prod_univ_succ, Fin.sum_univ_succ, sideFactor,
    soloNear,soloFar,hn,hf,he 1 0,he 2 0]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem homogeneous_inverse (P : Quintet) (hp : validQ P)
    (hn : P.near = 0) (hf : P.far = 2) (he : homogeneous P) :
    let T := smallData P
    let r := (delta T 0 - delta T 1)/UGap T
    let s := (delta T 1 - delta T 2)/VGap T
    let z := s/(r+s)
    let k := 1-(T.first 0 - T.first 1 - (1-z)*UGap T)/z^3
    let h := 1-(T.second 2 - T.second 1 - z*VGap T)/(1-z)^3
    0 < UGap T ∧ 0 < VGap T ∧ z = P.z 0 ∧ 1-(r+s) = P.x ∧
    k = P.k ∧ h = P.h ∧ UGap T/(z^2*(1-k)) = P.X ∧ VGap T/((1-z)^2*(1-h)) = P.Y := by
  let T := smallData P
  let z := P.z 0
  obtain ⟨hU,hV,hr,hs,h1,h2⟩ := homogeneous_signals P hn hf he
  have hz : 0 < z := (hp.1 0).1
  have ht : 0 < 1-z := sub_pos.mpr (hp.1 0).2
  have hx := sub_pos.mpr hp.2.2.1.2
  have hk := sub_pos.mpr hp.2.2.2.2.1.2
  have hh := sub_pos.mpr hp.2.2.2.2.2.1.2
  have hU' : 0 < UGap T := by
    rw [show UGap T = z^2*P.X*(1-P.k) from hU]
    exact mul_pos (mul_pos (pow_pos hz 2) hp.2.1.1) hk
  have hV' : 0 < VGap T := by
    rw [show VGap T = (1-z)^2*P.Y*(1-P.h) from hV]
    exact mul_pos (mul_pos (pow_pos ht 2) hp.2.2.2.1.1) hh
  have hz0 : 0 < P.z 0 := hz
  have ht0 : 0 < 1-P.z 0 := ht
  have hz1 : (1-P.z 0)*(1-P.x)+P.z 0*(1-P.x) = 1-P.x := by ring
  dsimp only
  rw [hr,hs,mul_div_cancel_right₀ _ hU'.ne',mul_div_cancel_right₀ _ hV'.ne',hz1,
    mul_div_cancel_right₀ _ hx.ne', h1, h2, add_sub_cancel_right, add_sub_cancel_right,
    mul_div_cancel_left₀ _ (pow_pos hz0 3).ne', mul_div_cancel_left₀ _ (pow_pos ht0 3).ne',
    sub_sub_cancel,sub_sub_cancel,sub_sub_cancel]
  refine ⟨hU',hV',rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [hU,div_eq_iff (mul_pos (pow_pos hz0 2) hk).ne']
    ring
  · rw [hV,div_eq_iff (mul_pos (pow_pos ht0 2) hh).ne']
    ring

end TypeFourteenProof
