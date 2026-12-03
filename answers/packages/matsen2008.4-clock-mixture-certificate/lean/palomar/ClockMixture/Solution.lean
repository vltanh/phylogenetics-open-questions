import ClockMixture.Main

namespace ClockMixtureChallenge
open ClockMixture

/-- Lemma 5, path factorization. Source-reviewed uncompiled proof draft. -/
theorem four_factor (s : Shape) (p : Edges) (i j : Fin 3) :
    four s p i j=leftVec s p i*rightVec s p j := by
  exact ClockMixture.four_factor s p i j

/-- Lemma 4, peak support. Source-reviewed uncompiled proof draft. -/
theorem peak_support {w : ℝ} {x y : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : UVec x) (hy : UVec y)
    (h0 : mean w x y 2 < mean w x y 0) (h1 : mean w x y 2 < mean w x y 1) :
    (Peak0 x ∧ Peak1 y) ∨ (Peak1 x ∧ Peak0 y) := by
  exact ClockMixture.peak_support hw hw' hx hy h0 h1

/-- Lemma 5, score identity. Source-reviewed uncompiled proof draft. -/
theorem score_factor (w : ℝ) (x y u v : Vec) :
    score (outerMix w x y u v)=
      w*((x 0-x 1)*(u 0-u 1))+(1-w)*((y 0-y 1)*(v 0-v 1)) := by
  exact ClockMixture.score_factor w x y u v

/-- Lemma 5, matching. Source-reviewed uncompiled proof draft. -/
theorem matching_of_score {w : ℝ} {x y u v : Vec} (hw : 0 < w) (hw' : w < 1)
    (hx : UVec x) (hy : UVec y) (hu : UVec u) (hv : UVec v)
    (hL0 : mean w x y 2 < mean w x y 0) (hL1 : mean w x y 2 < mean w x y 1)
    (hR0 : mean w u v 2 < mean w u v 0) (hR1 : mean w u v 2 < mean w u v 1)
    (hs : 0 < score (outerMix w x y u v)) :
    (Peak0 x ∧ Peak1 y ∧ Peak0 u ∧ Peak1 v) ∨
      (Peak1 x ∧ Peak0 y ∧ Peak1 u ∧ Peak0 v) := by
  exact ClockMixture.matching_of_score hw hw' hx hy hu hv hL0 hL1 hR0 hR1 hs

/-- Lemma 6. Source-reviewed uncompiled proof draft. -/
theorem wrong_quartet {s t a z : ℝ} (hs : 0 < s) (ha : 0 < a) (hst : s < t)
    (hu : Ultra s z a) (he : t*a=z*s) : z=t := by
  exact ClockMixture.wrong_quartet hs ha hst hu he

/-- Equations (7) and (8). Source-reviewed uncompiled proof draft. -/
theorem crossed_quartets (p : Edges) :
    pair crossed0 p 0 1*pair crossed0 p 2 5 = cross crossed0 p*pair crossed0 p 1 2 ∧
    pair crossed1 p 0 2*pair crossed1 p 1 5 = cross crossed1 p*pair crossed1 p 1 2 ∧
    pair crossed0 p 3 5*pair crossed0 p 0 4 = cross crossed0 p*pair crossed0 p 3 4 ∧
    pair crossed1 p 4 5*pair crossed1 p 0 3 = cross crossed1 p*pair crossed1 p 3 4 := by
  exact ClockMixture.crossed_quartets p

/-- Theorem 1. Source-reviewed uncompiled proof draft. -/
theorem crossed_certificate_impossible {w : ℝ} {p q : Edges}
    (hw : 0 < w) (hw' : w < 1) (hp : Positive p) (hq : Positive q)
    (hcp : Clock crossed0 p) (hcq : Clock crossed1 q) :
    ¬Certificate (dataL w crossed0 crossed1 p q) (dataR w crossed0 crossed1 p q)
      (dataM w crossed0 crossed1 p q) (dataZ w crossed0 crossed1 p q) := by
  exact ClockMixture.crossed_certificate_impossible hw hw' hp hq hcp hcq

/-- Proposition 7. Source-reviewed uncompiled proof draft. -/
theorem source_certificate (w bx ax byLeft ay bu au bv av zx zy : ℝ)
    (hw : 0 < w) (hw' : w < 1) (hax : 0 < ax) (hay : 0 < ay) (hau : 0 < au) (hav : 0 < av)
    (hzxL : zx < bx) (hzyL : zy < byLeft) (hzxR : zx < bu) (hzyR : zy < bv) :
    Certificate (mean w (pulse0 bx ax) (pulse1 byLeft ay))
      (mean w (pulse0 bu au) (pulse1 bv av))
      (outerMix w (pulse0 bx ax) (pulse1 byLeft ay) (pulse0 bu au) (pulse1 bv av))
      (mix w zx zy) := by
  exact ClockMixture.source_certificate w bx ax byLeft ay bu au bv av zx zy hw hw' hax hay hau hav hzxL hzyL hzxR hzyR

/-- Theorem 3. Source-reviewed uncompiled proof draft. -/
theorem perturbation_stability {e z z' : ℝ} {L R L' R' : Vec} {M M' : Mat}
    (hm : Margin e L R M z)
    (hL : ∀ i, |L' i-L i|≤e) (hR : ∀ i, |R' i-R i|≤e)
    (h00 : |M' 0 0-M 0 0|≤e) (h01 : |M' 0 1-M 0 1|≤e)
    (h10 : |M' 1 0-M 1 0|≤e) (h11 : |M' 1 1-M 1 1|≤e) (hz : |z'-z|≤e) :
    Certificate L' R' M' z' := by
  exact ClockMixture.perturbation_stability hm hL hR h00 h01 h10 h11 hz

/-- Theorem 2, admissibility. Source-reviewed uncompiled proof draft. -/
theorem central_positive (s : Shape) {a b u v h : ℝ} (hd : CentralDomain a b u v h) :
    Positive (centralEdges s a b u v h) := by
  exact ClockMixture.central_positive s hd

/-- Theorem 2, concrete model formulas. Source-reviewed uncompiled proof draft. -/
theorem central_moments (s : Shape) {a b u v h : ℝ} (hd : CentralDomain a b u v h) :
    leftVec s (centralEdges s a b u v h)=
      (if s.left then pulse1 (u^2) (a^2-u^2) else pulse0 (u^2) (a^2-u^2)) ∧
    rightVec s (centralEdges s a b u v h)=
      (if s.right then pulse1 (v^2) (b^2-v^2) else pulse0 (v^2) (b^2-v^2)) ∧
    cross s (centralEdges s a b u v h)=h^2 := by
  exact ClockMixture.central_moments s hd

/-- Theorem 2. Source-reviewed uncompiled proof draft. -/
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
  exact ClockMixture.central_certificate w a b u v h a' b' u' v' h' hw hw' hd hd'

end ClockMixtureChallenge
