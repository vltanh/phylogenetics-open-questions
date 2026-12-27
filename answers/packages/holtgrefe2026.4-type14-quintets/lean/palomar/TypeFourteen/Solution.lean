module

public import TypeFourteen

@[expose] public section

namespace TypeFourteen
open scoped BigOperators Topology

theorem mixed_switch_masses_identify (p z : Inheritance) (hp : positive p)
    (hz : positive z)
    (h : ∀ s, mixed s → switchMass p s = switchMass z s) :
    p = z := by
  exact TypeFourteenProof.mixed_switch_masses_identify p z hp hz h

theorem quintet_reversal_balance (p q : Inheritance) (hp : positive p)
    (hq : positive q) :
    quintetAgreesAcrossReversal p q ↔ q = complement p ∧ leftMass p = rightMass p := by
  exact TypeFourteenProof.quintet_reversal_balance p q hp hq

theorem five_injective (rev : Bool) : Function.Injective (five rev) := by
  exact TypeFourteenProof.five_injective rev

theorem five_mixed (s : Switch) (h : mixed s) :
    five true (flipped s) = five false s := by
  exact TypeFourteenProof.five_mixed s h

theorem five_laws (p q : Inheritance) (hp : positive p) (hq : positive q) :
    law (five false) p = law (five true) q ↔
      q = complement p ∧ leftMass p = rightMass p := by
  exact TypeFourteenProof.five_laws p q hp hq

theorem five_variation (p : Inheritance) :
    fiveTV p (complement p) = |leftMass p - rightMass p| := by
  exact TypeFourteenProof.five_variation p

theorem quartet_mixed_identification (p z : Inheritance) (hp : positive p)
    (hz : positive z) (h : quartetMixedAgrees p z) :
    z = p ∨ ((∀ i j, p i = p j) ∧ z = complement p) := by
  exact TypeFourteenProof.quartet_mixed_identification p z hp hz h

theorem quartet_classification (p q : Inheritance) (hp : positive p) (hq : positive q)
    (large : Bool) :
    quartetAcross large p q ↔ (q = complement p ∧ leftMass p = rightMass p) ∨
      (large = false ∧ (∀ i j, p i = p j) ∧ q = p) := by
  exact TypeFourteenProof.quartet_classification p q hp hq large

theorem sextet_directional_mass_positive (p : Inheritance) (hp : positive p) :
    0 < leftMass p + rightMass p := by
  exact TypeFourteenProof.sextet_directional_mass_positive p hp

theorem six_injective (rev : Bool) : Function.Injective (six rev) := by
  exact TypeFourteenProof.six_injective rev

theorem six_extreme (rev : Bool) (s : Switch) :
    six (!rev) s ≠ six rev allLeft ∧ six (!rev) s ≠ six rev allRight := by
  exact TypeFourteenProof.six_extreme rev s

theorem sextet_laws (p : Inheritance) (rev : Bool) :
    witnessMass rev (law (six rev) p) = leftMass p + rightMass p ∧
    witnessMass rev (law (six (!rev)) p) = 0 := by
  exact TypeFourteenProof.sextet_laws p rev

theorem uniform_weight (p : Inheritance) (η : ℝ) (he : η < 1/2)
    (hp : ∀ i, η ≤ p i ∧ p i ≤ 1-η) :
    η*(1-η) ≤ leftMass p + rightMass p := by
  exact TypeFourteenProof.uniform_weight p η he hp

theorem perturbed_witness_gap (w favored opposite epsilon : ℝ)
    (hf : w - epsilon ≤ favored) (ho : opposite ≤ epsilon) :
    w - 2 * epsilon ≤ favored - opposite := by
  exact TypeFourteenProof.perturbed_witness_gap w favored opposite epsilon hf ho

theorem coupled_gap (w favored opposite s : ℝ)
    (hf : s*w ≤ favored) (ho : opposite ≤ 1-s) :
    (1+w)*s - 1 ≤ favored - opposite := by
  exact TypeFourteenProof.coupled_gap w favored opposite s hf ho

theorem metric_witness_sign (pendant d : ℝ) (hd : 0 < d) :
    (pendant - d) - (pendant + d) < 0 ∧
    0 < (pendant + d) - (pendant - d) := by
  exact TypeFourteenProof.metric_witness_sign pendant d hd

theorem metric_difference (pendant d : ℝ) :
    (pendant-d)-(pendant+d) = -2*d ∧ (pendant+d)-(pendant-d) = 2*d := by
  exact TypeFourteenProof.metric_difference pendant d

theorem triple_contrasts (P : Spine) (i : Fin 3) :
    (probe P).L i = P.z i*(1-P.x) ∧ (probe P).R i = (1-P.z i)*(1-P.y) := by
  exact TypeFourteenProof.triple_contrasts P i

theorem middle_minimum (P : Spine) (hp : physical P) (i : Fin 3) :
    0 < (probe P).L i ∧ 0 < (probe P).R i := by
  exact TypeFourteenProof.middle_minimum P hp i

theorem pair_contrast (P : Spine) (i j : Fin 3) (h : i ≠ j) :
    (probe P).J i j =
      -(probe P).L i * (P.z j*P.X*sideFactor P.near P.k i j + (1-P.z j)*P.y) := by
  exact TypeFourteenProof.pair_contrast P i j h

theorem direction_identity (P : Spine) :
    direction (probe P) = (probe P).L 0 * (probe P).L 2 * P.z 1 * P.X *
      (sideFactor P.near P.k 2 1 - sideFactor P.near P.k 0 1) := by
  exact TypeFourteenProof.direction_identity P

theorem direction_recovery (P : Spine) (hp : physical P) :
    TypeFourteen.singleton (probe P) = P.near := by
  exact TypeFourteenProof.direction_recovery P hp

theorem both_ends (P : Spine) (hp : physical P) :
    TypeFourteen.singleton (probe P) = P.near ∧
    TypeFourteen.singleton (probe (reverseSpine P)) = P.far := by
  exact TypeFourteenProof.both_ends P hp

theorem orientation_determined (P Q : Spine) (hp : physical P) (hq : physical Q)
    (he : probe P = probe Q) : P.near = Q.near := by
  exact TypeFourteenProof.orientation_determined P Q hp hq he

theorem distinct_inverse (P : Spine) (hp : physical P) (i j : Fin 3) (hn : P.z i ≠ P.z j) :
    (probe P).R j ≠ (probe P).R i ∧
      1-P.x = ((probe P).L i * (probe P).R j - (probe P).L j * (probe P).R i) /
        ((probe P).R j - (probe P).R i) := by
  exact TypeFourteenProof.distinct_inverse P hp i j hn

theorem flat_signal (P : Spine) (hn : P.near = 0) (hf : P.far = 2) (he : flat P) :
    shared P = P.z 0 ^ 2 * P.X * (1-P.k) ∧
    (probe P).J 1 2 - (probe P).J 0 2 = shared P * (1-P.x) := by
  exact TypeFourteenProof.flat_signal P hn hf he

theorem flat_inverse (P : Spine) (hp : physical P) (hn : P.near = 0) (hf : P.far = 2)
    (he : flat P) :
    0 < shared P ∧ 1-P.x = ((probe P).J 1 2 - (probe P).J 0 2) / shared P := by
  exact TypeFourteenProof.flat_inverse P hp hn hf he

theorem effective_injective (P Q : Spine) (hp : physical P) (hq : physical Q)
    (hn : P.near = 0) (hf : P.far = 2) (e : readings P = readings Q) :
    P = Q := by
  exact TypeFourteenProof.effective_injective P Q hp hq hn hf e

theorem collinear (P : Spine) : area (probe P).L (probe P).R = 0 := by
  exact TypeFourteenProof.collinear P

theorem true_point (p : Coords ℝ) (i : Fin 3) :
    testPoint p (0,1,2) (Fin.natAdd 3 i) =
      (p (Fin.castAdd 6 i)*(1-p 5),(1-p (Fin.castAdd 6 i))*(1-p 6)) := by
  exact TypeFourteenProof.true_point p i

theorem true_assignment (p : Coords ℝ) : testArea p standard = 0 := by
  exact TypeFourteenProof.true_assignment p

theorem integral_test :
    candidates.all (fun t => decide (testArea sample t = 0 ↔ t = standard)) = true := by
  exact TypeFourteenProof.integral_test

theorem outside_witness (t : Assignment) (ht : t ∈ candidates) (h : t ≠ standard) :
    testArea (fun i => (sample i : ℝ)) t ≠ 0 := by
  exact TypeFourteenProof.outside_witness t ht h

theorem generic_roles :
    IsOpen {p | certified p} ∧ Dense {p | certified p} := by
  exact TypeFourteenProof.generic_roles

theorem role_recovery (p : Coords ℝ) (hp : certified p) (t : Assignment) (ht : t ∈ candidates) :
    testArea p t = 0 ↔ t = standard := by
  exact TypeFourteenProof.role_recovery p hp t ht

theorem stable_direction (P : Spine) (hp : physical P) (T : Contrast) (ε : ℝ)
    (hL : ∀ i, |T.L i| ≤ 1)
    (eL : ∀ i, |T.L i - (probe P).L i| ≤ 2*ε)
    (eJ : ∀ i, i ≠ 1 → |T.J i 1 - (probe P).J i 1| ≤ 4*ε) :
    |direction T - direction (probe P)| ≤ 12*ε := by
  exact TypeFourteenProof.stable_direction P hp T ε hL eL eJ

theorem stable_end (P : Spine) (hp : physical P) (T : Contrast) (δ : ℝ)
    (h : |direction T - direction (probe P)| ≤ δ)
    (hgap : δ < |direction (probe P)|) :
    TypeFourteen.singleton T = P.near := by
  exact TypeFourteenProof.stable_end P hp T δ h hgap

theorem short_mixed (P : Quintet) (i j : Fin 3) :
    (smallData P).mixedGap i j = (P.z i - P.z j)*(1-P.x) := by
  exact TypeFourteenProof.short_mixed P i j

theorem observed_tie (P : Quintet) (hp : validQ P) (i j : Fin 3) :
    (smallData P).mixedGap i j = 0 ↔ P.z i = P.z j := by
  exact TypeFourteenProof.observed_tie P hp i j

theorem tied_delta (P : Quintet) (i j : Fin 3) (he : P.z i = P.z j) :
    delta (smallData P) i - delta (smallData P) j =
      (1-P.x) * ((1-P.z i)*P.z (nextIdx i)*P.z (lastIdx i)*P.X *
        (soloNear P j-soloNear P i) +
        P.z i*(1-P.z (nextIdx i))*(1-P.z (lastIdx i))*P.Y *
        (soloFar P i-soloFar P j)) := by
  exact TypeFourteenProof.tied_delta P i j he

theorem tie_order (P : Quintet) (hp : validQ P) (i j : Fin 3)
    (hij : i ≠ j) (he : P.z i = P.z j) :
    delta (smallData P) j < delta (smallData P) i ↔ i = P.near ∨ j = P.far := by
  exact TypeFourteenProof.tie_order P hp i j hij he

theorem short_reversal (P Q : Quintet) (hp : validQ P) (hq : validQ Q)
    (hu : P.near = Q.far) (hv : P.far = Q.near)
    (i j : Fin 3) (hij : i ≠ j) (he : P.z i = P.z j) :
    smallData P ≠ smallData Q := by
  exact TypeFourteenProof.short_reversal P Q hp hq hu hv i j hij he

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
  exact TypeFourteenProof.homogeneous_signals P hn hf he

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
  exact TypeFourteenProof.homogeneous_inverse P hp hn hf he

theorem strict_drift (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (ho : i = P.near ∨ j = P.far) :
    min 0 ((smallData P).mixedGap i j) <
      delta (smallData P) i - delta (smallData P) j := by
  exact TypeFourteenProof.strict_drift P hp i j hij ho

theorem order_certificate (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (h : max 0 ((smallData P).mixedGap i j) ≤
      delta (smallData P) i - delta (smallData P) j) :
    i = P.near ∨ j = P.far := by
  exact TypeFourteenProof.order_certificate P hp i j hij h

theorem stable_certificate (P : Quintet) (hp : validQ P) (i j : Fin 3) (hij : i ≠ j)
    (a b c d f g ε : ℝ)
    (ha : |a - (smallData P).first i| ≤ ε) (hb : |b - (smallData P).second i| ≤ ε)
    (hc : |c - (smallData P).first j| ≤ ε) (hd : |d - (smallData P).second j| ≤ ε)
    (hm : |(f-g) - (smallData P).mixedGap i j| ≤ 2*ε)
    (hobs : max (4*ε) (f-g+6*ε) ≤ (a-b)-(c-d)) :
    i = P.near ∨ j = P.far := by
  exact TypeFourteenProof.stable_certificate P hp i j hij a b c d f g ε ha hb hc hd hm hobs

end TypeFourteen
