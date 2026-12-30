module

public import Bicomb.ChildCubic
public import Bicomb.ChildSmall
import all GroupElimination.ThresholdTable

@[expose] public noncomputable section
namespace Bicomb.ChildRule
open GroupElimination
variable {W : Weights} {u : ℝ} {v : ℕ → ℕ → ℝ} {N : ℕ}

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 4000 in
/-- The seven-leaf cubic case cannot arise even if the parent splits
need not follow the child kernel. -/
theorem exclude (h : ChildRule W v N) (m : ThresholdMoments W u) (hn : 8 ≤ N) : False := by
  have hc := m.cubic
  have d11 := h.down 1 1 (by decide) (by decide) (by omega)
  norm_num [split11 (W := W), h.base, h.symm 2 1 (by decide) (by decide)] at d11
  have f12 : v 1 2 = 1/3 := by
    linear_combination
      (-1/3)*d11
  have d12 := h.down 1 2 (by decide) (by decide) (by omega)
  norm_num [split12 (W := W), f12] at d12
  have f13 : v 1 3 = -(3*(v 2 2) - 1)/4 := by
    linear_combination
      (-3/4)*d12
  have d13 := h.down 1 3 (by decide) (by decide) (by omega)
  norm_num [split13 m, f13] at d13
  have d22 := h.down 2 2 (by decide) (by decide) (by omega)
  norm_num [split22 m, h.symm 3 2 (by decide) (by decide)] at d22
  have f14 : v 1 4 = -(5*(v 2 2) - 1)*(2*u^2 - u + 1)/4 := by
    linear_combination
      (-2*u^2 + u - 1)*d13 +
      ((2*u^2 - u + 1)/2)*d22 +
      ((v 1 4)*(2*u + 3)/14)*hc
  have f23 : v 2 3 = (50*(v 2 2)*u^2 - 25*(v 2 2)*u + 25*(v 2 2) - 10*u^2 + 5*u - 1)/40 := by
    linear_combination
      ((10*u^2 - 5*u + 1)/10)*d13 +
      (-(10*u^2 - 5*u + 11)/20)*d22 +
      (-(v 1 4)*(2*u + 3)/28)*hc
  have d14 := h.down 1 4 (by decide) (by decide) (by omega)
  norm_num [split14 m, f14] at d14
  have d23 := h.down 2 3 (by decide) (by decide) (by omega)
  norm_num [split23 m, f23] at d23
  have f15 : v 1 5 = -(1800*(v 2 2)*u^2 - 1500*(v 2 2)*u + 525*(v 2 2) - 600*(v 3 3)*u^2 + 500*(v 3 3)*u - 260*(v 3 3) -
      300*u^2 + 250*u - 79)/204 := by
    linear_combination
      (-5*(30*u^2 - 25*u + 13)/51)*d14 +
      (5*(30*u^2 - 25*u + 13)/51)*d23 +
      (5*(6*u + 1)*(4*(v 1 5) - 5*(v 2 2) + 1)/136)*hc
  have f24 : v 2 4 = (360*(v 2 2)*u^2 - 300*(v 2 2)*u + 105*(v 2 2) - 120*(v 3 3)*u^2 + 100*(v 3 3)*u - 120*(v 3 3) - 60*u^2 +
      50*u - 9)/102 := by
    linear_combination
      ((60*u^2 - 50*u + 9)/51)*d14 +
      (-10*(6*u^2 - 5*u + 6)/51)*d23 +
      (-(6*u + 1)*(4*(v 1 5) - 5*(v 2 2) + 1)/68)*hc
  have d15 := h.down 1 5 (by decide) (by decide) (by omega)
  norm_num [split15 m, f15] at d15
  have d24 := h.down 2 4 (by decide) (by decide) (by omega)
  norm_num [split24 m, f24] at d24
  have d33 := h.down 3 3 (by decide) (by decide) (by omega)
  norm_num [split33 m, h.symm 4 3 (by decide) (by decide)] at d33
  have f16 : v 1 6 = -5*(28770*(v 2 2)*u^2 - 21357*(v 2 2)*u + 6279*(v 2 2) - 6020*(v 3 3)*u^2 + 1050*(v 3 3)*u - 3878*(v 3 3)
      - 5050*u^2 + 3993*u - 919)/8364 := by
    linear_combination
      (5*(10*u^2 - 17*u - 5)/41)*d15 +
      (-5*(10*u^2 - 17*u - 5)/41)*d24 +
      (5*(10*u^2 - 17*u - 5)/82)*d33 +
      ((510*(v 1 6)*u - 867*(v 1 6) + 6300*(v 2 2)*u - 6510*(v 2 2) - 2100*(v 3 3)*u + 2170*(v 3 3) - 1050*u +
        1085)/4182)*hc
  have f25 : v 2 5 = (237300*(v 2 2)*u^2 - 7350*(v 2 2)*u + 32025*(v 2 2) + 313600*(v 3 3)*u^2 - 372400*(v 3 3)*u - 36260*(v 3
      3) - 67600*u^2 + 28000*u - 4207)/58548 := by
    linear_combination
      (-(1100*u^2 - 1050*u + 147)/287)*d15 +
      (10*(110*u^2 - 105*u - 14)/287)*d24 +
      (-5*(110*u^2 - 105*u - 14)/287)*d33 +
      (-5*(1122*(v 1 6)*u - 1071*(v 1 6) + 13860*(v 2 2)*u - 3990*(v 2 2) - 4620*(v 3 3)*u + 1330*(v 3 3) -
        2310*u + 665)/14637)*hc
  have f34 : v 3 4 = (59010*(v 2 2)*u^2 - 145089*(v 2 2)*u + 24738*(v 2 2) - 230300*(v 3 3)*u^2 + 230790*(v 3 3)*u - 5390*(v 3
      3) + 5210*u^2 + 11151*u - 2236)/58548 := by
    linear_combination
      ((590*u^2 - 511*u + 74)/287)*d15 +
      (-(590*u^2 - 511*u + 74)/287)*d24 +
      ((590*u^2 - 511*u - 213)/574)*d33 +
      ((30090*(v 1 6)*u - 26061*(v 1 6) + 371700*(v 2 2)*u - 74130*(v 2 2) - 123900*(v 3 3)*u + 24710*(v 3 3) -
        61950*u + 12355)/146370)*hc
  have d16 := h.down 1 6 (by decide) (by decide) (by omega)
  norm_num [split16 m, f16] at d16
  have d25 := h.down 2 5 (by decide) (by decide) (by omega)
  norm_num [split25 m, f25] at d25
  have d34 := h.down 3 4 (by decide) (by decide) (by omega)
  norm_num [split34 m, f34] at d34
  have f17 : v 1 7 = (6720*(v 2 2)*u^2 - 3780*(v 2 2)*u - 210*(v 2 2) - 4900*(v 3 3)*u + 1960*(v 3 3) - 420*(v 4 4)*u^2 +
      1155*(v 4 4)*u - 441*(v 4 4) - 1260*u^2 + 1015*u - 79)/264 := by
    linear_combination
      (-7*(20*u^2 - 55*u + 21)/88)*d16 +
      (7*(20*u^2 - 55*u + 21)/88)*d25 +
      (-7*(20*u^2 - 55*u + 21)/88)*d34 +
      (-(12240*(v 1 7)*u - 28236*(v 1 7) + 34860*(v 2 2)*u - 61509*(v 2 2) + 9800*(v 3 3)*u - 28910*(v 3 3) -
        7340*u + 13781)/10824)*hc
  have f26 : v 2 6 = -(47040*(v 2 2)*u^2 - 20160*(v 2 2)*u + 630*(v 2 2) + 22400*(v 3 3)*u^2 - 50400*(v 3 3)*u + 12880*(v 3 3)
      - 7140*(v 4 4)*u^2 + 10710*(v 4 4)*u - 3927*(v 4 4) - 10220*u^2 + 6930*u - 853)/2244 := by
    linear_combination
      ((140*u^2 - 210*u + 33)/44)*d16 +
      (-7*(20*u^2 - 30*u + 11)/44)*d25 +
      (7*(20*u^2 - 30*u + 11)/44)*d34 +
      ((6120*(v 1 7)*u - 6468*(v 1 7) + 17430*(v 2 2)*u - 8967*(v 2 2) + 4900*(v 3 3)*u - 8330*(v 3 3) - 3670*u +
        2303)/2706)*hc
  have f35 : v 3 5 = (30720*(v 2 2)*u^2 - 10980*(v 2 2)*u + 1140*(v 2 2) + 22400*(v 3 3)*u^2 - 38500*(v 3 3)*u + 8120*(v 3 3) -
      6120*(v 4 4)*u^2 + 7905*(v 4 4)*u - 5661*(v 4 4) - 7160*u^2 + 4465*u - 581)/4488 := by
    linear_combination
      (-(120*u^2 - 155*u + 23)/88)*d16 +
      ((120*u^2 - 155*u + 23)/88)*d25 +
      (-(120*u^2 - 155*u + 111)/88)*d34 +
      (-(73440*(v 1 7)*u - 62316*(v 1 7) + 209160*(v 2 2)*u - 64029*(v 2 2) + 58800*(v 3 3)*u - 87710*(v 3 3) -
        44040*u + 18461)/75768)*hc
  apply incompatible (x := v 2 2) (y := v 3 3) (z := v 4 4) hc
  · have e := h.compare 2 2 (by decide) (by decide) (by omega)
    norm_num [pairMass,
      split22 m, split13 m, clade21 (W := W), clade22 m,
      clade23 m, h.symm 4 2 (by decide) (by decide), f24, f24,
      f24, f13, f15] at e
    linear_combination
      (1)*e +
      ((6*(v 2 2) - 2*(v 3 3) - 1)*(138*(v 2 2)*u - 49*(v 2 2) - 12*u - 14)/714)*hc
  · have e := h.compare 2 3 (by decide) (by decide) (by omega)
    norm_num [pairMass,
      split23 m, split14 m, clade21 (W := W), clade22 m,
      clade23 m, clade24 m, h.symm 4 3 (by decide) (by decide), f34,
      f25, f25, f14, f34,
      f16, f23] at e
    linear_combination
      (1)*e +
      ((20722800*(v 2 2)^2*u^3 - 15119370*(v 2 2)^2*u^2 + 12909435*(v 2 2)^2*u - 2858940*(v 2 2)^2 - 12691000*(v
        2 2)*(v 3 3)*u^3 + 8834700*(v 2 2)*(v 3 3)*u^2 - 7563150*(v 2 2)*(v 3 3)*u + 1346275*(v 2 2)*(v 3 3) -
        7185260*(v 2 2)*u^3 + 5272704*(v 2 2)*u^2 - 2794527*(v 2 2)*u + 423803*(v 2 2) + 2538200*(v 3 3)*u^3 -
        1766940*(v 3 3)*u^2 + 652190*(v 3 3)*u - 366275*(v 3 3) + 608140*u^3 - 449766*u^2 + 120004*u +
        30731)/4098360)*hc
  · have e := h.compare 2 4 (by decide) (by decide) (by omega)
    norm_num [pairMass,
      split24 m, split15 m, clade21 (W := W), clade22 m,
      clade24 m, clade25 m, f26, f26,
      f15, f35, f17, f24] at e
    linear_combination
      (1)*e +
      ((7410009600*(v 2 2)^2*u^3 - 5963176800*(v 2 2)^2*u^2 + 1009048320*(v 2 2)^2*u - 749356020*(v 2 2)^2 +
        5464972800*(v 2 2)*(v 3 3)*u^3 - 10771790400*(v 2 2)*(v 3 3)*u^2 + 6705805680*(v 2 2)*(v 3 3)*u -
        86673300*(v 2 2)*(v 3 3) - 1950933600*(v 2 2)*(v 4 4)*u^3 + 2765107800*(v 2 2)*(v 4 4)*u^2 - 1547821440*(v
        2 2)*(v 4 4)*u + 348112485*(v 2 2)*(v 4 4) - 3120314400*(v 2 2)*u^3 + 2909428200*(v 2 2)*u^2 -
        816014232*(v 2 2)*u + 268031049*(v 2 2) - 2644992000*(v 3 3)^2*u^3 + 4253172000*(v 3 3)^2*u^2 -
        2574608400*(v 3 3)^2*u - 523392800*(v 3 3)^2 + 650311200*(v 3 3)*(v 4 4)*u^3 - 921702600*(v 3 3)*(v 4
        4)*u^2 + 558544860*(v 3 3)*(v 4 4)*u + 3127320*(v 3 3)*(v 4 4) - 694058400*(v 3 3)*u^3 + 1488064200*(v 3
        3)*u^2 - 920822220*(v 3 3)*u + 111639820*(v 3 3) + 325155600*(v 4 4)*u^3 - 460851300*(v 4 4)*u^2 +
        253709802*(v 4 4)*u - 69935229*(v 4 4) + 314218800*u^3 - 319260900*u^2 + 106553106*u - 27828557)/197072568)*hc
  · have e := h.compare 3 3 (by decide) (by decide) (by omega)
    norm_num [pairMass,
      split33 m, split15 m, clade21 (W := W), clade23 m,
      clade25 m, h.symm 5 3 (by decide) (by decide), f35, f35,
      f26, f15, f35, f17] at e
    linear_combination
      (1)*e +
      (-(4031251200*(v 2 2)^2*u^3 - 2712888000*(v 2 2)^2*u^2 + 405501480*(v 2 2)^2*u - 336668220*(v 2 2)^2 +
        805305600*(v 2 2)*(v 3 3)*u^3 - 4213488000*(v 2 2)*(v 3 3)*u^2 + 2561697720*(v 2 2)*(v 3 3)*u -
        106827060*(v 2 2)*(v 3 3) - 654901200*(v 2 2)*(v 4 4)*u^3 + 1129140000*(v 2 2)*(v 4 4)*u^2 - 657598590*(v
        2 2)*(v 4 4)*u + 175863555*(v 2 2)*(v 4 4) - 1562050800*(v 2 2)*u^3 + 1280676000*(v 2 2)*u^2 -
        253906686*(v 2 2)*u + 141925395*(v 2 2) - 716352000*(v 3 3)^2*u^3 + 1705928000*(v 3 3)^2*u^2 -
        931831600*(v 3 3)^2*u - 241299800*(v 3 3)^2 + 218300400*(v 3 3)*(v 4 4)*u^3 - 376380000*(v 3 3)*(v 4
        4)*u^2 + 225363900*(v 3 3)*(v 4 4)*u + 313140*(v 3 3)*(v 4 4) - 61450800*(v 3 3)*u^3 + 576788000*(v 3
        3)*u^2 - 368821180*(v 3 3)*u + 12855640*(v 3 3) + 109150200*(v 4 4)*u^3 - 188190000*(v 4 4)*u^2 +
        106507176*(v 4 4)*u - 26555700*(v 4 4) + 148362600*u^3 - 138088000*u^2 + 30022988*u - 13384040)/65690856)*hc

end Bicomb.ChildRule
