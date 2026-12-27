module

public import TypeFourteen.ShortDefs

@[expose] public section

namespace TypeFourteen
open scoped BigOperators Topology

theorem mixed_switch_masses_identify (p z : Inheritance) (hp : positive p)
    (hz : positive z)
    (h : ∀ s, mixed s → switchMass p s = switchMass z s) :
    p = z := by
  sorry

theorem quintet_reversal_balance (p q : Inheritance) (hp : positive p)
    (hq : positive q) :
    quintetAgreesAcrossReversal p q ↔ q = complement p ∧ leftMass p = rightMass p := by
  sorry

theorem five_injective (rev : Bool) : Function.Injective (five rev) := by
  sorry

theorem five_mixed (s : Switch) (h : mixed s) :
    five true (flipped s) = five false s := by
  sorry

theorem five_laws (p q : Inheritance) (hp : positive p) (hq : positive q) :
    law (five false) p = law (five true) q ↔
      q = complement p ∧ leftMass p = rightMass p := by
  sorry

theorem five_variation (p : Inheritance) :
    fiveTV p (complement p) = |leftMass p - rightMass p| := by
  sorry

theorem quartet_mixed_identification (p z : Inheritance) (hp : positive p)
    (hz : positive z) (h : quartetMixedAgrees p z) :
    z = p ∨ ((∀ i j, p i = p j) ∧ z = complement p) := by
  sorry

theorem quartet_classification (p q : Inheritance) (hp : positive p) (hq : positive q)
    (large : Bool) :
    quartetAcross large p q ↔ (q = complement p ∧ leftMass p = rightMass p) ∨
      (large = false ∧ (∀ i j, p i = p j) ∧ q = p) := by
  sorry

theorem sextet_directional_mass_positive (p : Inheritance) (hp : positive p) :
    0 < leftMass p + rightMass p := by
  sorry

theorem six_injective (rev : Bool) : Function.Injective (six rev) := by
  sorry

theorem six_extreme (rev : Bool) (s : Switch) :
    six (!rev) s ≠ six rev allLeft ∧ six (!rev) s ≠ six rev allRight := by
  sorry

theorem sextet_laws (p : Inheritance) (rev : Bool) :
    witnessMass rev (law (six rev) p) = leftMass p + rightMass p ∧
    witnessMass rev (law (six (!rev)) p) = 0 := by
  sorry

theorem uniform_weight (p : Inheritance) (η : ℝ) (he : η < 1/2)
    (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) :
    η*(1-η) ≤ leftMass p + rightMass p := by
  sorry

theorem perturbed_witness_gap (w favored opposite epsilon : ℝ)
    (hf : w - epsilon ≤ favored) (ho : opposite ≤ epsilon) :
    w - 2 * epsilon ≤ favored - opposite := by
  sorry

theorem coupled_gap (w favored opposite s : ℝ)
    (hf : s*w ≤ favored) (ho : opposite ≤ 1-s) :
    (1+w)*s - 1 ≤ favored - opposite := by
  sorry

theorem metric_witness_sign (pendant d : ℝ) (hd : 0 < d) :
    (pendant - d) - (pendant + d) < 0 ∧
    0 < (pendant + d) - (pendant - d) := by
  sorry

theorem metric_difference (pendant d : ℝ) :
    (pendant-d)-(pendant+d) = -2*d ∧ (pendant+d)-(pendant-d) = 2*d := by
  sorry

theorem triple_contrasts (P : Spine) (i : Fin 3) :
    (probe P).L i = P.z i*(1-P.x) ∧ (probe P).R i = (1-P.z i)*(1-P.y) := by
  sorry

theorem middle_minimum (P : Spine) (hp : physical P) (i : Fin 3) :
    0 < (probe P).L i ∧ 0 < (probe P).R i := by
  sorry

theorem pair_contrast (P : Spine) (i j : Fin 3) (h : i ≠ j) :
    (probe P).J i j =
      -(probe P).L i * (P.z j*P.X*sideFactor P.near P.k i j + (1-P.z j)*P.y) := by
  sorry

theorem direction_identity (P : Spine) :
    direction (probe P) = (probe P).L 0 * (probe P).L 2 * P.z 1 * P.X *
      (sideFactor P.near P.k 2 1 - sideFactor P.near P.k 0 1) := by
  sorry

theorem direction_recovery (P : Spine) (hp : physical P) :
    TypeFourteen.singleton (probe P) = P.near := by
  sorry

theorem both_ends (P : Spine) (hp : physical P) :
    TypeFourteen.singleton (probe P) = P.near ∧
    TypeFourteen.singleton (probe (reverseSpine P)) = P.far := by
  sorry

theorem orientation_determined (P Q : Spine) (hp : physical P) (hq : physical Q)
    (he : probe P = probe Q) : P.near = Q.near := by
  sorry

theorem distinct_inverse (P : Spine) (hp : physical P) (i j : Fin 3) (hn : P.z i ≠ P.z j) :
    (probe P).R j ≠ (probe P).R i ∧
      1-P.x = ((probe P).L i * (probe P).R j - (probe P).L j * (probe P).R i) /
        ((probe P).R j - (probe P).R i) := by
  sorry

theorem flat_signal (P : Spine) (hn : P.near = 0) (hf : P.far = 2) (he : flat P) :
    shared P = P.z 0 ^ 2 * P.X * (1-P.k) ∧
    (probe P).J 1 2 - (probe P).J 0 2 = shared P * (1-P.x) := by
  sorry

theorem flat_inverse (P : Spine) (hp : physical P) (hn : P.near = 0) (hf : P.far = 2)
    (he : flat P) :
    0 < shared P ∧ 1-P.x = ((probe P).J 1 2 - (probe P).J 0 2) / shared P := by
  sorry

theorem effective_injective (P Q : Spine) (hp : physical P) (hq : physical Q)
    (hn : P.near = 0) (hf : P.far = 2) (e : readings P = readings Q) :
    P = Q := by
  sorry

theorem collinear (P : Spine) : area (probe P).L (probe P).R = 0 := by
  sorry

theorem true_point (p : Coords ℝ) (i : Fin 3) :
    testPoint p (0,1,2) (Fin.natAdd 3 i) =
      (p (Fin.castAdd 6 i)*(1-p 5),(1-p (Fin.castAdd 6 i))*(1-p 6)) := by
  sorry

theorem true_assignment (p : Coords ℝ) : testArea p standard = 0 := by
  sorry

theorem integral_test :
    candidates.all (fun t => decide (testArea sample t = 0 ↔ t = standard)) = true := by
  sorry

theorem outside_witness (t : Assignment) (ht : t ∈ candidates) (h : t ≠ standard) :
    testArea (fun i => (sample i : ℝ)) t ≠ 0 := by
  sorry

theorem generic_roles :
    IsOpen {p | certified p} ∧ Dense {p | certified p} := by
  sorry

theorem role_recovery (p : Coords ℝ) (hp : certified p) (t : Assignment) (ht : t ∈ candidates) :
    testArea p t = 0 ↔ t = standard := by
  sorry

theorem stable_direction (P : Spine) (hp : physical P) (T : Contrast) (ε : ℝ)
    (hL : ∀ i, |T.L i| ≤ 1)
    (eL : ∀ i, |T.L i - (probe P).L i| ≤ 2*ε)
    (eJ : ∀ i, i ≠ 1 → |T.J i 1 - (probe P).J i 1| ≤ 4*ε) :
    |direction T - direction (probe P)| ≤ 12*ε := by
  sorry

theorem stable_end (P : Spine) (hp : physical P) (T : Contrast) (δ : ℝ)
    (h : |direction T - direction (probe P)| ≤ δ)
    (hgap : δ < |direction (probe P)|) :
    TypeFourteen.singleton T = P.near := by
  sorry

theorem short_mixed (P : Quintet) (i j : Fin 3) :
    (smallData P).mixedGap i j = (P.z i - P.z j)*(1-P.x) := by
  sorry

theorem observed_tie (P : Quintet) (hp : validQ P) (i j : Fin 3) :
    (smallData P).mixedGap i j = 0 ↔ P.z i = P.z j := by
  sorry

theorem tied_delta (P : Quintet) (i j : Fin 3) (he : P.z i = P.z j) :
    delta (smallData P) i - delta (smallData P) j =
      (1-P.x) * ((1-P.z i)*P.z (nextIdx i)*P.z (lastIdx i)*P.X *
        (soloNear P j-soloNear P i) +
        P.z i*(1-P.z (nextIdx i))*(1-P.z (lastIdx i))*P.Y *
        (soloFar P i-soloFar P j)) := by
  sorry

theorem tie_order (P : Quintet) (hp : validQ P) (i j : Fin 3)
    (hij : i ≠ j) (he : P.z i = P.z j) :
    delta (smallData P) j < delta (smallData P) i ↔ i = P.near ∨ j = P.far := by
  sorry

theorem short_reversal (P Q : Quintet) (hp : validQ P) (hq : validQ Q)
    (hu : P.near = Q.far) (hv : P.far = Q.near)
    (i j : Fin 3) (hij : i ≠ j) (he : P.z i = P.z j) :
    smallData P ≠ smallData Q := by
  sorry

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
  sorry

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
  sorry

theorem strict_drift (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (ho : i = P.near ∨ j = P.far) :
    min 0 ((smallData P).mixedGap i j) <
      delta (smallData P) i - delta (smallData P) j := by
  sorry

theorem order_certificate (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (h : max 0 ((smallData P).mixedGap i j) ≤
      delta (smallData P) i - delta (smallData P) j) :
    i = P.near ∨ j = P.far := by
  sorry

theorem stable_certificate (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (a b c d f g ε : ℝ)
    (ha : |a - (smallData P).first i| ≤ ε) (hb : |b - (smallData P).second i| ≤ ε)
    (hc : |c - (smallData P).first j| ≤ ε) (hd : |d - (smallData P).second j| ≤ ε)
    (hm : |(f-g) - (smallData P).mixedGap i j| ≤ 2*ε)
    (hobs : max (4*ε) (f-g+6*ε) ≤ (a-b)-(c-d)) :
    i = P.near ∨ j = P.far := by
  sorry

end TypeFourteen
