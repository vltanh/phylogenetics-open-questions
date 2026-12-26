module
public import MixtureRisk.Failure
public import MixtureRisk.Projection
public import MixtureRisk.Hits
public import MixtureRisk.Check
public section

namespace MixtureRiskChallenge
open MixtureRisk Finset Filter Topology
open scoped Classical

section
variable {X : Type} [Fintype X] [Nonempty X]
theorem alphabet_pos (X : Type) [Fintype X] [Nonempty X] : 0 < q X :=
  MixtureRisk.alphabet_pos X
end

section
variable {X : Type} [Fintype X] [Nonempty X]
theorem row_law (m : ℝ) (hm : m ∈ Set.Icc (0:ℝ) 1) (a : X) :
    law (K m a) :=
  MixtureRisk.row_law m hm a
end

section
variable {X : Type} [Fintype X] [Nonempty X]
theorem row_pos (m : ℝ) (hm : m ∈ Set.Ico (0:ℝ) 1) (a b : X) :
    0 < K m a b :=
  MixtureRisk.row_pos m hm a b
end

section
variable {X : Type} [Fintype X] [Nonempty X]
theorem factor_pos (X : Type) [Fintype X] [Nonempty X] (m : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    0 < D m X :=
  MixtureRisk.factor_pos X m hm
end

section
variable {X : Type} [Fintype X] [Nonempty X]
theorem overlap (t m : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (a z : X) :
    pull t m a z = if a=z then 1 else 1-D m X*(t-m) :=
  MixtureRisk.overlap t m hm a z
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem cov_sum (w t u : I → ℝ) (hw : law w) :
    2*cov w t u = ∑ i, ∑ j, w i*w j*(t i-t j)*(u i-u j) :=
  MixtureRisk.cov_sum w t u hw
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem positive_cov (w t u : I → ℝ) (hw : law w)
    (order : ∀ i j, 0 ≤ (t i-t j)*(u i-u j))
    (i j : I) (wi : 0 < w i) (wj : 0 < w j)
    (strict : 0 < (t i-t j)*(u i-u j)) : 0 < cov w t u :=
  MixtureRisk.positive_cov w t u hw order i j wi wj strict
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem centered (w t u : I → ℝ) (A B : ℝ) (hw : law w) :
    mean w (fun i => (1-A*(t i-mean w t)) * (1-B*(u i-mean w u))) =
      1 + A*B*cov w t u :=
  MixtureRisk.centered w t u A B hw
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem expand_star (w t u : I → ℝ) (f : X × X × X → ℝ) :
    mean (star w t u) f =
      (∑ a : X, mean w (fun i => ∑ b : X, ∑ d : X, base (t i) (u i) a b d*f (a,b,d))) / q X :=
  MixtureRisk.expand_star w t u f
end

section
variable {I : Type} [Fintype I]
theorem rate_interval (w R : I → ℝ) (hw : law w) (hr : ∀ i, 0 ≤ R i)
    (j : I) (wj : 0 < w j) (pj : 0 < R j) (b : ℝ) (hb : 0 < b) :
    mean w (fun i => Real.exp (-R i*b)) ∈ Set.Ioo (0:ℝ) 1 :=
  MixtureRisk.rate_interval w R hw hr j wj pj b hb
end

section
variable {I : Type} [Fintype I]
theorem rate_cov (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    0 < cov w (fun a => Real.exp (-R a*b)) (fun a => Real.exp (-R a*d)) :=
  MixtureRisk.rate_cov w R hw i j wi wj lt b d hb hd
end

section
variable {I : Type} [Fintype I]
theorem pairing (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (s b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    let L := fun x : ℝ => mean w (fun a => Real.exp (-R a*x))
    L (s+b)*L (s+d) < L s * L (s+b+d) :=
  MixtureRisk.pairing w R hw i j wi wj lt s b d hb hd
end

section
variable {I : Type} [Fintype I]
theorem strict_distance (w R : I → ℝ) (hw : law w) (hr : ∀ i, 0 ≤ R i) (j : I)
    (wj : 0 < w j) (pj : 0 < R j) : StrictMono (MixtureRisk.dist w R) :=
  MixtureRisk.strict_distance w R hw hr j wj pj
end

section
variable {I : Type} [Fintype I]
theorem exchange (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (s b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    MixtureRisk.dist w R s + MixtureRisk.dist w R (s+b+d) < MixtureRisk.dist w R (s+b) + MixtureRisk.dist w R (s+d) :=
  MixtureRisk.exchange w R hw i j wi wj lt s b d hb hd
end

section
variable {I : Type} [Fintype I]
theorem continuous_distance (w R : I → ℝ) (hw : law w) : Continuous (MixtureRisk.dist w R) :=
  MixtureRisk.continuous_distance w R hw
end

section
variable {I : Type} [Fintype I]
theorem sorting (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (a b c d e : ℝ) (ab : a < b) (bc : b < c) (cd : c < d) :
    low (MixtureRisk.dist w R) a b c d e < mid (MixtureRisk.dist w R) a b c d e ∧
    mid (MixtureRisk.dist w R) a b c d e < high (MixtureRisk.dist w R) a b c d e :=
  MixtureRisk.sorting w R hw i j wi wj lt a b c d e ab bc cd
end

section
variable {I : Type} [Fintype I]
theorem thresholds (g : ℝ → ℝ) (mono : StrictMono g) (cont : Continuous g)
    (a b c d : ℝ) (ab : a < b) (bc : b < c) (cd : c < d)
    (base : low g a b c d 0 < mid g a b c d 0 ∧ mid g a b c d 0 < high g a b c d 0) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ low g a b c d u = mid g a b c d 0 ∧
      low g a b c d v = high g a b c d 0 ∧
      ∀ e, risk g a b c d e = if e < u then 2/3 else if e < v then 1/3 else 0 :=
  MixtureRisk.thresholds g mono cont a b c d ab bc cd base
end

section
theorem factorize {X Y I J : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype J] [Nonempty J]
    (s : I → X) (t : I → Y) (Q : I → ℝ)
    (w : J → ℝ) (A : J → X → ℝ) (B : J → Y → ℝ)
    (hw : law w) (ha : ∀ j, law (A j)) (hb : ∀ j, law (B j))
    (fac : ∀ i, Q i = ∑ j, w j*A j (s i)*B j (t i)) :
    separable Q s t (q J) :=
  MixtureRisk.factorize s t Q w A B hw ha hb fac
end

section
variable {X Y I : Type} [Fintype I] [Fintype X] [Fintype Y]
theorem project (p : I → ℝ) (s : I → X) (f : X → ℝ) :
    mean (marginal p s) f = mean p (fun i => f (s i)) :=
  MixtureRisk.project p s f
end

section
variable {X Y I : Type} [Fintype I] [Fintype X] [Fintype Y]
theorem split_bound (s : I → X) (t : I → Y) (p Q : I → ℝ) (r : ℝ)
    (hp : law p) (hr : 0 < r) (hq : ∀ i, 0 < Q i)
    (left : ∀ x, 0 < marginal p s x) (right : ∀ y, 0 < marginal p t y)
    (factor : separable Q s t r) :
    score p Q ≤ score p (fun i => r*marginal p s (s i)*marginal p t (t i)) :=
  MixtureRisk.split_bound s t p Q r hp hr hq left right factor
end

section
variable {I : Type} [Fintype I]
theorem gain (p a z : I → ℝ) (δ : ℝ) (hp : law p) (ha : ∀ i, 0 < a i)
    (lo : ∀ i, -1 ≤ z i) (hd : 0 ≤ δ) (cap : δ ≤ 1/2) :
    score p a + δ * mean p z - 2*δ^2 * mean p (fun i => (z i)^2) ≤
      score p (fun i => a i * (1+δ*z i)) :=
  MixtureRisk.gain p a z δ hp ha lo hd cap
end

section
variable {I : Type} [Fintype I]
theorem improve (p a z : I → ℝ) (hp : law p) (ha : ∀ i, 0 < a i)
    (lo : ∀ i, -1 ≤ z i) (good : 0 < mean p z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      score p a < score p (fun i => a i * (1+δ*z i)) :=
  MixtureRisk.improve p a z hp ha lo good
end

section
variable {I : Type} [Fintype I]
theorem transport (p P Q W : I → ℝ) (ε g c : ℝ)
    (hp : law p) (hP : law P) (mass : ∀ i, (1-ε)*p i ≤ P i)
    (le : ε ≤ 1) (lo : 0 < c) (lW : ∀ i, c ≤ W i)
    (rangeQ : ∀ i, Q i ∈ Set.Ioc (0:ℝ) 1)
    (gap : score p Q + g ≤ score p W)
    (cost : 0 < (1-ε)*g + ε*Real.log c) :
    score P Q < score P W :=
  MixtureRisk.transport p P Q W ε g c hp hP mass le lo lW rangeQ gap cost
end

section
variable {I : Type} [Fintype I]
theorem eventual_mass (p : I → ℝ) (P : I → ℝ) (f : ℕ → I → ℝ)
    (ε : ℝ) (le : ε ≤ 1) (nn : ∀ n i, 0 ≤ f n i)
    (margin : ∀ i, 0 < p i → (1-ε)*p i < P i)
    (limit : ∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (P i))) :
    ∀ᶠ n in Filter.atTop, ∀ i, (1-ε)*p i ≤ f n i :=
  MixtureRisk.eventual_mass p P f ε le nn margin limit
end

section
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
theorem lift_law (p : I → ℝ) (e : I → Y) (hp : law p) : law (liftLaw p e) :=
  MixtureRisk.lift_law p e hp
end

section
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
theorem lift_score (p : I → ℝ) (e : I → Y) (Q : Y → ℝ) :
    score (liftLaw p e) Q = score p (Q ∘ e) :=
  MixtureRisk.lift_score p e Q
end

section
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
omit [Fintype Y] in
theorem lift_lower (p : I → ℝ) (e : I → Y) (inj : Function.Injective e)
    (P : Y → ℝ) (v : ℝ) (nn : ∀ y, 0 ≤ P y) (lo : ∀ i, v*p i ≤ P (e i)) :
    ∀ y, v*liftLaw p e y ≤ P y :=
  MixtureRisk.lift_lower p e inj P v nn lo
end

section
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
theorem cushion (g : ℝ) (hg : 0 < g) :
    ∃ s : ℝ, s ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < g + 2*Real.log (1-s) :=
  MixtureRisk.cushion g hg
end

section
variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
theorem positive_radius (g c : ℝ) (hg : 0 < g) :
    ∃ ε : ℝ, ε ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < (1-ε)*g + ε*Real.log c :=
  MixtureRisk.positive_radius g c hg
end

section
variable {X : Type} [Fintype X] [Nonempty X]
theorem smoothed (m n δ s : ℝ)
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (x : X × X × X × X) :
    (1-δ)*((1-m)/q X * ((1-n)/q X) / q X)*(s/q X)^2 ≤ smooth m n δ s x :=
  MixtureRisk.smoothed m n δ s hm hn hd hs x
end

section
variable {X : Type} [Fintype X] [Nonempty X]
theorem diag_bound (m n δ s : ℝ)
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (x : X × X × X) :
    wrong m n δ x * (1-s)^2 ≤ smooth m n δ s (diag x) :=
  MixtureRisk.diag_bound m n δ s hm hn hd hs x
end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
theorem star_law (X : Type) [Fintype X] [Nonempty X] (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    law (star (X := X) w t u) :=
  MixtureRisk.star_law X w t u hw ht hu
end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
theorem star_marginals (X : Type) [Fintype X] [Nonempty X] (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    marginal (star (X := X) w t u) (fun x => (x.1,x.2.1)) = joint (mean w t) ∧
    marginal (star (X := X) w t u) (fun x => (x.1,x.2.2)) = joint (mean w u) :=
  MixtureRisk.star_marginals X w t u hw ht hu
end

section
variable {I X : Type} [Fintype X] [Nonempty X] [Fintype I]
theorem quartet_mass (X : Type) [Fintype X] [Nonempty X] (a b c d e : ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (he : e ∈ Set.Icc (0:ℝ) 1) : law (quartet (X := X) a b c d e) :=
  MixtureRisk.quartet_mass X a b c d e ha hb hc hd he
end

section
variable {I X : Type} [Fintype X] [Nonempty X] [Fintype I]
theorem diagonal_lower (w a b c d e : I → ℝ) (hw : law w)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) (v : ℝ) (small : ∀ i, v ≤ a i*c i*e i)
    (x : X × X × X) :
    v*star w b d x ≤ generated w a b c d e (diag x) :=
  MixtureRisk.diagonal_lower w a b c d e hw ha hb hc hd he v small x
end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
theorem expected_excess (X : Type) [Fintype X] [Nonempty X]
    (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (m n : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (mt : mean w t = m) (mu : mean w u = n) :
    mean (star (X := X) w t u) (excess m n) =
      (q X-1)/q X * (D m X * D n X * cov w t u) :=
  MixtureRisk.expected_excess X w t u hw ht hu m n hm hn mt mu
end

section
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
theorem competitor (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (hm : mean w t ∈ Set.Ioo (0:ℝ) 1) (hn : mean w u ∈ Set.Ioo (0:ℝ) 1)
    (Q : X × X × X × X → ℝ) (pos : ∀ x, 0 < Q x) (sep : otherFit Q) :
    score (star w t u) (Q ∘ diag) ≤ score (star (X := X) w t u) (model (mean w t) (mean w u)) :=
  MixtureRisk.competitor w t u hw ht hu hm hn Q pos sep
end

section
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
theorem candidate (X : Type) [Fintype X] [Nonempty X] (size : 1 < q X)
    (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (m n : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (mt : mean w t = m) (mu : mean w u = n) (dep : 0 < cov w t u) :
    ∃ δ : ℝ, δ ∈ Set.Ioo (0:ℝ) 1 ∧
      (∀ x : X × X × X, 0 < wrong m n δ x) ∧
      score (star (X := X) w t u) (model m n) < score (star (X := X) w t u) (wrong m n δ) :=
  MixtureRisk.candidate X size w t u hw ht hu m n hm hn mt mu dep
end

section
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
theorem retain (p : X × X × X → ℝ) (hp : law p)
    (m n δ s : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (pos : ∀ x : X × X × X, 0 < wrong m n δ x) :
    score p (wrong m n δ) + 2*Real.log (1-s) ≤ score p (smooth m n δ s ∘ diag) :=
  MixtureRisk.retain p hp m n δ s hm hn hd hs pos
end

section
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
theorem minimum (X : Type) [Fintype X] [Nonempty X] (m n δ s : ℝ)
    (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (hd : δ ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : X × X × X × X, c ≤ smooth m n δ s x :=
  MixtureRisk.minimum X m n δ s hm hn hd hs
end

section
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
theorem neighborhood (X : Type) [Fintype X] [Nonempty X] (size : 1 < q X)
    (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (hm : mean w t ∈ Set.Ioo (0:ℝ) 1) (hn : mean w u ∈ Set.Ioo (0:ℝ) 1)
    (dep : 0 < cov w t u) :
    ∃ δ s ε : ℝ, δ ∈ Set.Ioo (0:ℝ) 1 ∧ s ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ P : X × X × X × X → ℝ, law P →
      (∀ y, (1-ε)*liftLaw (star w t u) diag y ≤ P y) →
      ∀ Q, (∀ y, Q y ∈ Set.Ioc (0:ℝ) 1) → otherFit Q →
        score P Q < score P (smooth (mean w t) (mean w u) δ s) :=
  MixtureRisk.neighborhood X size w t u hw ht hu hm hn dep
end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
omit [Nonempty X] in
theorem change_split (m n δ s : ℝ) (x : X × X × X × X) :
    smooth m n δ s x = quartet (1-s) (1-s) m n (1-δ)
      (x.1,x.2.2.1,x.2.1,x.2.2.2) :=
  MixtureRisk.change_split m n δ s x
end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
theorem mixed_law (X : Type) [Fintype X] [Nonempty X]
    (w a b c d e : I → ℝ) (hw : law w)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) : law (generated (X := X) w a b c d e) :=
  MixtureRisk.mixed_law X w a b c d e hw ha hb hc hd he
end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
omit [Fintype I] in
theorem bounds (R : I → ℝ) (hr : ∀ i, 0 ≤ R i) (x : ℝ) (hx : 0 ≤ x) :
    ∀ i, attenuation R x i ∈ Set.Icc (0:ℝ) 1 :=
  MixtureRisk.bounds R hr x hx
end

section
variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
omit [Fintype I] in
theorem short_edges (R : I → ℝ) (M a c e : ℝ) (hM : ∀ i, R i ≤ M)
    (length : 0 ≤ a+c+e) (i : I) :
    Real.exp (-M*(a+c+e)) ≤ attenuation R a i * attenuation R c i * attenuation R e i :=
  MixtureRisk.short_edges R M a c e hM length i
end

section
variable {I : Type} [Fintype I]
theorem failure (X : Type) [Fintype X] [Nonempty X] (size : 1 < q X)
    (w R : I → ℝ) (hw : law w) (hr : ∀ i, 0 ≤ R i) (M : ℝ) (hM : ∀ i, R i ≤ M)
    (i j : I) (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    ∃ δ s r : ℝ, δ ∈ Set.Ioo (0:ℝ) 1 ∧ s ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < r ∧
      ∀ a c e : ℝ, 0 < a → 0 < c → 0 < e → a+c+e < r →
      let P := generated (X := X) w (attenuation R a) (attenuation R b)
        (attenuation R c) (attenuation R d) (attenuation R e)
      ∀ f : ℕ → X × X × X × X → ℝ, (∀ n, law (f n)) →
      (∀ y, Filter.Tendsto (fun n => f n y) Filter.atTop (nhds (P y))) →
      ∀ᶠ n in Filter.atTop, ∀ Q, (∀ y, Q y ∈ Set.Ioc (0:ℝ) 1) → otherFit Q →
        score (f n) Q < score (f n) (smooth (laplace w R b) (laplace w R d) δ s) :=
  MixtureRisk.failure X size w R hw hr M hM i j wi wj lt b d hb hd
end

section
variable {I : Type} [Fintype I]
theorem boundary (g : ℝ → ℝ) (mono : StrictMono g) (a b : ℝ) (ha : 0 < a) :
    let h := g (2*b+a) - 2*g (a+b) + g (3*a)
    (2*g (a+b) < g (2*b+a) + g (3*a) ↔ 0 < h) ∧
    (g (2*b+a) + g (3*a) < 2*g (a+b) ↔ h < 0) ∧
    (2*g (a+b) = g (2*b+a) + g (3*a) ↔ h = 0) ∧
    2*g (a+b) < 2*g (2*a+b) :=
  MixtureRisk.boundary g mono a b ha
end

section
variable {I : Type} [Fintype I]
theorem falling (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    let g := MixtureRisk.dist w R
    g (2*(b+t)+a) - 2*g (a+(b+t)) + g (3*a) <
      g (2*b+a) - 2*g (a+b) + g (3*a) :=
  MixtureRisk.falling w R hw i j wi wj lt a b t hb ht
end

section
variable {I : Type} [Fintype I]
theorem mixture_region (p W : I → ℝ) (hp : law p) (g c : ℝ)
    (hg : 0 < g) (hc : 0 < c) (lb : ∀ i, c ≤ W i) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, ∀ P, law P → (∀ i, (1-ε)*p i ≤ P i) →
      ∀ Q, (∀ i, Q i ∈ Set.Ioc (0:ℝ) 1) → score p Q + g ≤ score p W →
      score P Q < score P W :=
  MixtureRisk.mixture_region p W hp g c hg hc lb
end

section
variable {I : Type} [Fintype I]
theorem model_inclusion {Y : Type} (S : Y → ℝ) (A B C E : Set Y)
    (witness : Y) (hw : witness ∈ A) (includeA : A ⊆ B)
    (includeE : E ⊆ C) (loss : ∀ y ∈ C, S y < S witness) :
    witness ∈ B ∧ ∀ y ∈ E, S y < S witness :=
  MixtureRisk.model_inclusion S A B C E witness hw includeA includeE loss
end

section
theorem project_metric (x x' y y' z z' : ℝ)
    (xy : x+x' ≤ y+y') (xz : x+x' ≤ z+z')
    (a₁ : z' ≤ x+y) (a₂ : y' ≤ x+z)
    (b₁ : y ≤ x+z') (b₂ : z ≤ x+y')
    (c₁ : z ≤ x'+y) (c₂ : y' ≤ x'+z')
    (d₁ : y ≤ x'+z) (d₂ : z' ≤ x'+y') :
    ∃ a b c d e : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
      (x-(a+b))^2+(x'-(c+d))^2+(y-(a+c+e))^2+(y'-(b+d+e))^2+
        (z-(a+d+e))^2+(z'-(b+c+e))^2 = (y+y'-(z+z'))^2/4 :=
  MixtureRisk.project_metric x x' y y' z z' xy xz a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
end

section
theorem contrast_bound (a b c d : ℝ) :
    (a+b-(c+d))^2/4 ≤ a^2+b^2+c^2+d^2 :=
  MixtureRisk.contrast_bound a b c d
end

section
theorem residual_gap (x x' y y' z z' X X' Y Y' Z Z' : ℝ)
    (xy : x+x' < y+y') (xz : x+x' < z+z')
    (other : Y+Y' ≤ X+X' ∧ X+X' = Z+Z') :
    (y+y'-(z+z'))^2/4 <
      (x-X)^2+(x'-X')^2+(y-Y)^2+(y'-Y')^2+(z-Z)^2+(z'-Z')^2 :=
  MixtureRisk.residual_gap x x' y y' z z' X X' Y Y' Z Z' xy xz other
end

section
variable {J : Type} [Fintype J]
theorem packing (K : J → J → ℝ) (p u v : J → ℝ)
    (left : ∀ j, ∑ i, u i*K i j = 1) (right : ∀ i, ∑ j, K i j*v j = p i)
    (nv : ∀ j, 0 ≤ v j) :
    mean u p = ∑ j, v j ∧
      ∀ f, (∀ j, ∑ i, f i*K i j ≤ 1) → mean f p ≤ mean u p :=
  MixtureRisk.packing K p u v left right nv
end

section
variable {J : Type} [Fintype J]
theorem tail_test (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (a : ℝ)
    (inner : ∀ n, Filter.Tendsto (F n) Filter.atTop (nhds (G n)))
    (outer : Filter.Tendsto G Filter.atTop (nhds a))
    (mono : ∀ n, Monotone (F n)) (anti : Antitone G) :
    0 < a ↔ ∃ c : ℝ, 0 < c ∧ ∀ n, ∃ m, c < F n m :=
  MixtureRisk.tail_test F G a inner outer mono anti
end

section
variable {X J : Type} [Fintype X] [Fintype J]
theorem first_last (p : X → ℝ) (H A B : J → X → ℝ) (U : X → ℝ)
    (K : J → J → ℝ) (u : J → ℝ) (hp : law p)
    (pos : ∀ j, 0 < mean p (H j)) (nb : ∀ j x, 0 ≤ B j x)
    (part : ∀ x, ∑ j, B j x = U x)
    (left : ∀ j x, ∑ i, A i x*H j x = H j x)
    (right : ∀ i x, ∑ j, H i x*B j x = H i x)
    (first : ∀ i j, mean p (fun x => A i x*H j x) = u i*K i j*mean p (H j))
    (last : ∀ i j, mean p (fun x => H i x*B j x) = K i j*mean p (B j)) :
    (∀ j, ∑ i, u i*K i j = 1) ∧ mean u (fun i => mean p (H i)) = mean p U ∧
    ∀ f, (∀ j, ∑ i, f i*K i j ≤ 1) → mean f (fun i => mean p (H i)) ≤ mean p U :=
  MixtureRisk.first_last p H A B U K u hp pos nb part left right first last
end

section
variable {X J : Type} [Fintype X] [Fintype J]
theorem integrated {I : Type} [Fintype I] (w : I → ℝ) (p : I → J → ℝ) (u : J → ℝ) :
    mean w (fun i => mean u (p i)) = mean u (fun j => mean w (fun i => p i j)) :=
  MixtureRisk.integrated w p u
end

section
theorem numerical_mean : mean (fun _ : Bool => 1/2) signal = centre ∧
    (13:ℝ)/50 < (3:ℝ)/4 * (D centre (Fin 4) * D centre (Fin 4) *
    cov (fun _ => 1/2) signal signal) :=
  MixtureRisk.numerical_mean
end

section
theorem second_moment : mean seed (fun x => (noise x)^2) < 7/2 :=
  MixtureRisk.second_moment
end

section
theorem numerical_bounds :
    (13:ℝ)/50/50-2*(1/50:ℝ)^2*(7/2) - 2/4999 > 19/10000 ∧
    (1-1/50:ℝ)*(1-centre)^2*(1/5000)^2/4^5 > 1/2^37 ∧
    (1-1/21000:ℝ)*(19/10000)-37/21000 > 0 ∧
    (1-2/21000:ℝ)*(((7:ℝ)/8)^2+((7:ℝ)/8)^32)/2 > centre^2 :=
  MixtureRisk.numerical_bounds
end

section
theorem certificate (G V c : ℝ) (lo : (13:ℝ)/50 < G)
    (hi : V < 7/2) (floor : (1:ℝ)/2^37 < c) :
    let g := (1/50)*G - 2*(1/50:ℝ)^2 * V + 2 * Real.log (1-1/5000)
    0 < (1-1/21000)*g + (1/21000)*Real.log c :=
  MixtureRisk.certificate G V c lo hi floor
end

end MixtureRiskChallenge
