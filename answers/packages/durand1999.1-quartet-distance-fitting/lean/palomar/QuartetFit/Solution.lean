module
public import QuartetFit.Projection
public noncomputable section

namespace QuartetFitChallenge
open QuartetFit Filter Topology

theorem basic_contrast (g : Gauge) (x : Data) :
    width g * |A x - B x| ≤ 4 * g.score x :=
  QuartetFit.basic_contrast g x

theorem width_pos (g : Gauge) : 0 < width g :=
  QuartetFit.width_pos g

theorem cross_contrasts (g : Gauge) (x : Data) :
    width g * |C x-B x| ≤ 4*g.score x ∧ width g * |C x-A x| ≤ 4*g.score x :=
  QuartetFit.cross_contrasts g x

theorem fit_realizes (x : Data) (hm : MetricInput x) (hab : A x ≤ B x) (hbc : B x ≤ C x) :
    InCone (fit x) :=
  QuartetFit.fit_realizes x hm hab hbc

theorem fit_score (g : Gauge) (x : Data) (h : B x ≤ C x) :
    g.score (x-fit x) = width g * delta x :=
  QuartetFit.fit_score g x h

theorem proj_bound (g : Gauge) (x y : Data) (hab : A x ≤ B x) (hbc : B x ≤ C x)
    (ht : TreeSums y) : width g * delta x ≤ g.score (x-y) :=
  QuartetFit.proj_bound g x y hab hbc ht

theorem strict_split (g : Gauge) (x y : Data) (hab : A x < B x) (hbc : B x ≤ C x)
    (ht : TreeSums y) (hfit : g.score (x-y) ≤ g.score (x-fit x)) : A y < B y ∧ B y = C y :=
  QuartetFit.strict_split g x y hab hbc ht hfit

theorem recovers (g : Gauge) (x r : Data) (w : ℝ)
    (hB : B r - A r = 2*w) (hC : C r - A r = 2*w)
    (small : g.score (x-r) < width g*w/2) : A x < B x ∧ A x < C x :=
  QuartetFit.recovers g x r w hB hC small

theorem radius_witness (g : Gauge) (w : ℝ) (hw : 0 < w) :
    let r := paths (2*w) (2*w) (2*w) (2*w) w
    let x := boundary w
    MetricInput x ∧ A x = B x ∧ B x < C x ∧ g.score (x-r) = width g*w/2 :=
  QuartetFit.radius_witness g w hw

theorem mismatch_region (l s t : ℝ) (hl : 0 < l) (hs : l < s) (ht : 0 < t) (ht' : t < 1) :
    let x := raw l s t
    A x < C x ∧ (B x < A x ↔ 2*l*s < t*(l^2+s^2)) ∧
    (A x = B x ↔ 2*l*s = t*(l^2+s^2)) :=
  QuartetFit.mismatch_region l s t hl hs ht ht'

theorem empirical_margin (x y : Data) (γ : ℝ) (gapA : γ ≤ A x-B x) (gapC : γ ≤ C x-B x)
    (close : ∀ i, |y i-x i| < γ/4) : B y < A y ∧ B y < C y :=
  QuartetFit.empirical_margin x y γ gapA gapC close

theorem convergent_pairings (a b c : ℕ → ℝ) (x y z : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds x))
    (hb : Filter.Tendsto b Filter.atTop (nhds y))
    (hc : Filter.Tendsto c Filter.atTop (nhds z))
    (hxy : y < x) (hyz : y < z) :
    ∀ᶠ n in Filter.atTop, b n < a n ∧ b n < c n :=
  QuartetFit.convergent_pairings a b c x y z ha hb hc hxy hyz

theorem corrected_path (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    -Real.log (1-2*mismatch (q*r)) = -Real.log q - Real.log r :=
  QuartetFit.corrected_path q r hq hr

theorem finite_example :
    let x := raw (1/4) (3/4) (3/4)
    A x = 104/128 ∧ B x = 98/128 ∧ C x = 110/128 :=
  QuartetFit.finite_example

end QuartetFitChallenge
