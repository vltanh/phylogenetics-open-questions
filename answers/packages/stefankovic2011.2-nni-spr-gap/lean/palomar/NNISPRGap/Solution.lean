module

public import NNISPRGap.Main

@[expose] public noncomputable section

open NNISPRGap

namespace NNISPRGapChallenge

open scoped Classical
open MeasureTheory

theorem five_leaf_trap :
    validCore trap ∧ validCore mode ∧
    coreScore trap = 11 ∧ coreScore mode = 10 ∧ leafSPR trap mode ∧
    (∀ T, validCore T → T ≠ mode → coreScore mode < coreScore T) ∧
    (∀ U, validCore U → coreNNI trap U → 12 ≤ coreScore U) := by
  exact @NNISPRGap.five_leaf_trap

theorem five_leaf_two_step_descent (T : Core) (h : validCore T) (hT : T ≠ mode) :
    (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
      (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
        coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T) := by
  exact @NNISPRGap.five_leaf_two_step_descent T h hT

theorem slow {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ} {w : Distribution Ω}
    {P : Kernel Ω} {u z : Ω} {B : Finset Ω} {g : ℝ}
    (hw : ∀ x, 0 < w x) (hP : stochastic P) (hs : stationary P (normalized w))
    (hu : u ∉ B) (hb : B.card ≤ 2*n)
    (hl : ∀ y, y ≠ u → y ∉ B → P u y = 0)
    (hn : ∀ y ∈ B, Real.log (w y) + g ≤ Real.log (w u))
    (hz : Real.log (w u) + g ≤ Real.log (w z)) (t : ℕ) :
    1 - (2 * (n:ℝ) * t + 1) * Real.exp (-g) ≤ tv (run P u t) (normalized w) := by
  exact @NNISPRGap.slow Ω _ _ n w P u z B g hw hP hs hu hb hl hn hz t

theorem average_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Kernel Ω} {π : Distribution Ω} {V : Ω → ℝ} {z : Ω} {a h L : ℝ}
    (hP : stochastic P) (hπ : pmf π) (hs : stationary P π)
    (hv : ∀ x, 0 ≤ V x ∧ V x ≤ L) (hh : 0 < h) (hd : drift P V z a h)
    (t : ℕ) (ht : 0 < t) (hc : L + 2*a*t ≤ (t:ℝ)*h/8) (x : Ω) :
    tv (run P x t) π ≤ 1/8 := by
  exact @NNISPRGap.average_mixes Ω _ _ P π V z a h L hP hπ hs hv hh hd t ht hc x

theorem heat_chain {Ω : Type} [Fintype Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ}
    (hw : ∀ x, 0 < w x) (hk : blocks n k) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) := by
  exact @NNISPRGap.heat_chain Ω _ n w k hw hk

theorem log_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    (∀ x, 0 ≤ potential w z x) ∧
      drift (heat w k) (potential w z) z (2*n) (g / (4*n)) := by
  exact @NNISPRGap.log_drift Ω _ _ n w k z g hn hw hk hg hi

theorem fast {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n D : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : ∀ x, 0 < w x)
    (hk : blocks n k) (hg : 256 * (n:ℝ)^2 ≤ g)
    (hi : improves w z k g) (hr : ∀ x, potential w z x ≤ D * (n:ℝ)^2 * g) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) ∧
    ∀ x, tv (run (heat w k) x (64*D*n^3)) (normalized w) ≤ 1/8 := by
  exact @NNISPRGap.fast Ω _ _ n D w k z g hn hD hw hk hg hi hr

theorem reads_word {E I : Type} [Fintype E] {s : E → I → Bool}
    (hs : ∀ e, ∃ i, s e i = true) : reads (word s) := by
  exact @NNISPRGap.reads_word E I _ s hs

theorem edge_bound {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (hf : reads f) (x : X) (i : E) :
    site f a x ≤ 1 - a i := by
  exact @NNISPRGap.edge_bound E X _ a ha f hf x i

theorem many_changes {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    (∑ z, if 2 ≤ (flips z).card then massAt a z else 0) ≤ total a ^ 2 := by
  exact @NNISPRGap.many_changes E _ a ha

theorem site_law {E X : Type} [Fintype E] [Fintype X] {a : E → ℝ} (ha : legal a)
    (f : Report E X) : pmf (site f a) := by
  exact @NNISPRGap.site_law E X _ _ a ha f

theorem compare_site {E X : Type} [Fintype E] {a b : E → ℝ} (ha : legal a)
    (f : Report E X) (x : X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ e c, r * change (a e) c ≤ change (b e) c) :
    r ^ Fintype.card E * site f a x ≤ site f b x := by
  exact @NNISPRGap.compare_site E X _ a b ha f x r hr h

theorem profile_max {E X : Type} [Fintype E] {N : ℕ}
    (f : Report E X) (d : Fin N → X) :
    (∃ a, legal a ∧ likelihood f d a = peak f d) ∧
      ∀ a, legal a → likelihood f d a ≤ peak f d := by
  exact @NNISPRGap.profile_max E X _ N f d

theorem floor_legal {E : Type} {a : E → ℝ} {δ : ℝ} (ha : legal a)
    (hδ : δ ∈ Set.Icc (0:ℝ) (3/4)) :
    legal (floorAt a δ) ∧ ∀ e c, (1-δ) * change (a e) c ≤ change (floorAt a δ e) c := by
  exact @NNISPRGap.floor_legal E a δ ha hδ

theorem compare_integral {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {μ : Measure (E → ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, legal a) {r v : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a, legal a → v ≤ μ.real (box a r)) :
    v * r ^ (Fintype.card E * N) * peak f d ≤ integrated f d μ ∧
      integrated f d μ ≤ peak f d := by
  exact @NNISPRGap.compare_integral E X _ _ N f d μ _ hμ r v hr hv

theorem reconstruction {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} (h : f z = x)
    {b : ℝ} (hb : 0 ≤ b) (hz : ∀ e ∈ flips z, b ≤ a e) :
    (b/3) ^ (flips z).card * (1 - total a) ≤ site f a x := by
  exact @NNISPRGap.reconstruction E X _ a ha f x z h b hb hz

theorem one_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} {z : E → Letter} {i : E} (hz : flips z = {i})
    (h : ∀ y, f y = x → (flips y).card < 2 → y = z) :
    site f a x ≤ a i/3 + total a ^ 2 := by
  exact @NNISPRGap.one_change E X _ a ha f x z i hz h

theorem no_change {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} (h : ∀ y, f y = f 0 → (flips y).card < 2 → y = 0) :
    1 - total a ≤ site f a (f 0) ∧ site f a (f 0) ≤ 1 - total a + 2 * total a ^ 2 := by
  exact @NNISPRGap.no_change E X _ a ha f h

theorem uniform_probability {E : Type} [Fintype E] :
    IsProbabilityMeasure (uniformJC E) ∧ ∀ᵐ a ∂(uniformJC E), legal a := by
  exact @NNISPRGap.uniform_probability E _

theorem uniform_integral {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (1-r)^Fintype.card E * r^(Fintype.card E * N) * peak f d ≤
    integrated f d (uniformJC E) ∧ integrated f d (uniformJC E) ≤ peak f d := by
  exact @NNISPRGap.uniform_integral E X _ _ N f d r hr

theorem interior_boxes {E : Type} [Fintype E] {μ : Measure (E → ℝ)} [IsFiniteMeasure μ]
    (h : fullSupport μ) {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) :
    ∃ v : ℝ, 0 < v ∧ ∀ a, legal a → v ≤ μ.real (box a r) := by
  exact @NNISPRGap.interior_boxes E _ μ _ h r hr

theorem chernoff {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p) (N : ℕ)
    (A : X → Prop) {t : ℝ} (ht : |t| ≤ 1) (b : ℝ) :
    chance (iid p N) (fun d => (N:ℝ)*b ≤ t*tally A d) ≤
      Real.exp ((N:ℝ)*(chance p A * (t+t^2)-b)) := by
  exact @NNISPRGap.chernoff X _ p hp N A t ht b

theorem scale_exists {n : ℕ} (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ Real.exp (L/100000)) :
    ∃ q : Scale n, q.s = Real.exp (-L) ∧ q.L = L ∧
      q.δ = Real.exp (-L-L/10000) ∧ q.T = Real.exp (-L+L/20000) ∧
      q.H = Real.exp (-L+L/10000) := by
  exact @NNISPRGap.scale_exists n hn L hL h

theorem scored_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} {a b : E → ℝ} (ha : legal a) (hb : legal b)
    (hA : total a ≤ q.H) (hB : total b ≤ q.H)
    {k l : ℕ} (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2)
    (h : cutRealization f g q.s b x k l) :
    Real.exp (((k:ℝ)-l-1/1000)*q.L) * site f a x ≤ site g b x := by
  exact @NNISPRGap.scored_site E X _ n q f g x a b ha hb hA hB k l hk hl h

theorem constant_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} (hf : isolated f x 0) (hg : g 0 = x)
    {a b : E → ℝ} (ha : legal a) (hb : legal b) (hA : total a ≤ q.H)
    (hB : total b ≤ q.H) (h : total b ≤ total a + 8*q.s) :
    Real.exp (-18*q.s) * site f a x ≤ site g b x := by
  exact @NNISPRGap.constant_site E X _ n q f g x hf hg a b ha hb hA hB h

theorem retained_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} {a b : E → ℝ} (ha : legal a) (hb : legal b)
    (hl : ∀ e, q.δ ≤ a e) (hA : total a ≤ q.H) (hB : total b ≤ q.H)
    (h : preserved f g a b x) :
    Real.exp (-1/(n:ℝ)) * site f a x ≤ site g b x := by
  exact @NNISPRGap.retained_site E X _ n q f g x a b ha hb hl hA hB h

theorem universal_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f : Report E X} (hf : reachable n f) (x : X) {a : E → ℝ} (ha : legal a)
    (hl : ∀ e, q.δ ≤ a e) (hu : total a ≤ q.H) :
    Real.exp (-3*(n:ℝ)*q.L) ≤ site f a x := by
  exact @NNISPRGap.universal_site E X _ n q f hf x a ha hl hu

theorem sum_increments (p r : ℝ) (h : Letter → ℝ) :
    (∑ u, change p u * ∑ v, change r v * h (u + v)) = ∑ t, change (merged p r) t * h t := by
  exact @NNISPRGap.sum_increments p r h

theorem collapse_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {B : Finset E} {i j : E} (hi : i ∉ B) (hj : j ∈ B) (g : Report E X) (x : X) :
    site (fun z => g (zeroOn B (joinAt i j z))) a x =
      site (g ∘ zeroOn B) (suppress i j a) x := by
  exact @NNISPRGap.collapse_site E X _ a ha B i j hi hj g x

theorem projection_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {f g : Report E X} {x : X} {a b : E → ℝ}
    (ha : legal a) (hb : legal b) (hB : total b ≤ q.H) (h : projection f g q.s a b x) :
    Real.exp (-1/(n:ℝ)) * site f a x ≤ site g b x := by
  exact @NNISPRGap.projection_site E X _ n q hm f g x a b ha hb hB h

theorem varied_count {X R : Type} [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) {d : Fin N → X} (hd : good D q d) :
    tally (fun x => x ≠ D.o) d ≤ 4*(n:ℝ)*N*q.s := by
  exact @NNISPRGap.varied_count X R _ n N D q hr d hd

theorem trial_peak {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f) :
    Real.exp (-128 * (n:ℝ)^2 * gap q N) ≤ peak f d := by
  exact @NNISPRGap.trial_peak E X R _ _ n N D q hr hm d hd f hf

theorem optimizer_bound {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n) (hN : 0 < N)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f)
    {a : E → ℝ} (ha : legal a) (h : likelihood f d a = peak f d) (i : E) :
    a i ≤ q.T := by
  exact @NNISPRGap.optimizer_bound E X R _ _ n N D q hr hm hN d hd f hf a ha h i

theorem floored_peak {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n) (hN : 0 < N)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f) :
    ∃ a : E → ℝ, shortFit q a ∧ (∀ i, a i ≤ q.T) ∧
      Real.exp (-4*(N:ℝ)*q.s) * peak f d ≤ likelihood f d a := by
  exact @NNISPRGap.floored_peak E X R _ _ n N D q hr hm hN d hd f hf

theorem charge_sum {X R : Type} [Fintype R] {D : Classes X R} {n N : ℕ}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) {d : Fin N → X} (hd : good D q d)
    (C : Plan D) :
    2*gap q N + 4*(N:ℝ)*q.s ≤ ∑ j, charge C q (d j) := by
  exact @NNISPRGap.charge_sum X R _ D n N q hr d hd C

theorem charge_site {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g)
    {C : Plan D} {a b : E → ℝ} (ha : shortFit q a) (hb : realizes C q f g a b) (x : X) :
    Real.exp (charge C q x) * site f a x ≤ site g b x := by
  exact @NNISPRGap.charge_site E X R _ _ D n q hm f g hf hg C a b ha hb x

theorem edit_profile {E X R : Type} [Fintype E] [Fintype X] [Fintype R] {D : Classes X R}
    {n N : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (hr : Fintype.card R ≤ 2*n)
    (hN : 0 < N) {d : Fin N → X} (hd : good D q d)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g) (he : edit D q f g) :
    Real.exp (2*gap q N) * peak f d ≤ peak g d := by
  exact @NNISPRGap.edit_profile E X R _ _ _ D n N q hm hr hN d hd f g hf hg he

theorem jump_error {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (3/4)) :
    jump t ∈ Set.Icc (0:ℝ) (3/4) ∧ jump t ≤ t ∧ |jump t - t| ≤ 2*t^2 := by
  exact @NNISPRGap.jump_error t ht

theorem tiny_noise {n : ℕ} (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ Real.exp (L/100000)) :
    ∃ q : Scale n, q.s = Real.exp (-L) ∧ q.L = L ∧ 100000 * (n:ℝ) * q.H^2 ≤ q.s := by
  exact @NNISPRGap.tiny_noise n hn L hL h

theorem probability_error {E X : Type} [Fintype E] [Fintype X] {a : E → ℝ} (ha : legal a)
    (f : Report E X) (A : X → Prop) (B : (E → Letter) → Prop)
    (h : ∀ z, (flips z).card < 2 → (A (f z) ↔ B z)) :
    |chance (site f a) A - chance (massAt a) B| ≤ total a ^ 2 := by
  exact @NNISPRGap.probability_error E X _ _ a ha f A B h

theorem component_signals {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (S : Component E D) :
    (∀ i, |chance (site S.f (edgeLaw S q.s)) (D.A i) - q.s * intensity S i| ≤ 3*q.H^2) ∧
    chance (site S.f (edgeLaw S q.s)) (other D) ≤ q.H^2 := by
  exact @NNISPRGap.component_signals E X R _ _ D n q hm S

theorem mixture_centered {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (ht : 100000*(n:ℝ)*q.H^2 ≤ q.s)
    (S U : Component E D) (hw : ∀ i, D.w i = (intensity S i + intensity U i)/2) :
    centered D q (mixture S U q.s) := by
  exact @NNISPRGap.mixture_centered E X R _ _ D n q hm ht S U hw

theorem chance_exists {X R : Type} [Fintype X] [Fintype R] {p : Distribution X} (hp : pmf p)
    (A : R → X → Prop) :
    chance p (fun x => ∃ i, A i x) ≤ ∑ i, chance p (A i) := by
  exact @NNISPRGap.chance_exists X R _ _ p hp A

theorem split_tail {X R : Type} [Fintype X] {D : Classes X R} {n : ℕ} (q : Scale n)
    (N : ℕ) {p : Distribution X} (hp : centered D q p) (i : R) :
    chance (iid p N) (fun d => (N:ℝ)*q.s/10000 < |tally (D.A i) d - N*q.s*D.w i|) ≤
    2 * singleTail q N := by
  exact @NNISPRGap.split_tail X R _ D n q N p hp i

theorem other_tail {X R : Type} [Fintype X] {D : Classes X R} {n : ℕ} (q : Scale n)
    (N : ℕ) {p : Distribution X} (hp : centered D q p) :
    chance (iid p N) (fun d => (N:ℝ)*q.s/(10000*n) < tally (other D) d) ≤
    singleTail q N := by
  exact @NNISPRGap.other_tail X R _ D n q N p hp

theorem good_sample {X R : Type} [Fintype X] [Fintype R] {D : Classes X R} {n N : ℕ}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hN : abundant q N)
    {p : Distribution X} (hp : centered D q p) :
    chance (iid p N) (fun d => ¬ good D q d) ≤ failureBound q N := by
  exact @NNISPRGap.good_sample X R _ _ D n N q hr hN p hp

theorem log_budget {n N m : ℕ} (q : Scale n) (h : q.s = Real.exp (-q.L))
    (hm : m ≤ 2*n) (hN : abundant q N) :
    (m:ℝ)*(1 + Real.log ((N:ℝ)+1)) ≤ gap q N := by
  exact @NNISPRGap.log_budget n N m q h hm hN

theorem eventual_integral {E X : Type} [Fintype E] [Fintype X] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) {μ : Measure (E → ℝ)} (hμ : prior μ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (f : Report E X) (d : Fin N → X),
      covered q f d (integrated f d μ) := by
  exact @NNISPRGap.eventual_integral E X _ _ n q hm μ hμ

theorem uniform_covered {E X : Type} [Fintype E] [Fintype X] {n N : ℕ} (q : Scale n)
    (h : q.s = Real.exp (-q.L)) (hm : Fintype.card E ≤ 2*n) (hN : abundant q N)
    (f : Report E X) (d : Fin N → X) :
    covered q f d (integrated f d (uniformJC E)) := by
  exact @NNISPRGap.uniform_covered E X _ _ n N q h hm hN f d

theorem local_edits {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    {n : ℕ} (G : Construction Ω E X R n) (q : Scale n) :
    edit G.D q (G.F (G.lift trap)) (G.F (G.lift mode)) ∧
    (∀ x ∈ G.boundary, edit G.D q (G.F x) (G.F (G.lift trap))) ∧
    ∀ x, x ≠ G.lift mode → ∃ y, share G.k x y ∧ edit G.D q (G.F x) (G.F y) := by
  exact @NNISPRGap.local_edits Ω E X R _ _ _ n G q

theorem log_range {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x)) :
    (∀ x, 0 < w x) ∧ ∀ x, potential w (G.lift mode) x ≤ 256*(n:ℝ)^2*gap q N := by
  exact @NNISPRGap.log_range Ω E X R _ _ _ _ n N G q hN d hd w hw

theorem log_gain {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x))
    {x y : Ω} (he : edit G.D q (G.F x) (G.F y)) :
    Real.log (w x) + gap q N ≤ Real.log (w y) := by
  exact @NNISPRGap.log_gain Ω E X R _ _ _ _ n N G q hN d hd w hw x y he

theorem mixing_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ}
    (G : Construction Ω E X R n) (q : Scale n) (hN : abundant q N)
    {d : Fin N → X} (hd : good G.D q d) {w : Distribution Ω}
    (hw : ∀ x, covered q (G.F x) d (w x)) :
    separated G w (gap q N) := by
  exact @NNISPRGap.mixing_separation Ω E X R _ _ _ _ _ n N G q hN d hd w hw

theorem both_weights {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n)
    (hs : q.s = Real.exp (-q.L)) (ht : 100000*(n:ℝ)*q.H^2 ≤ q.s)
    (hN : abundant q N) {μ : Ω → Measure (E → ℝ)}
    (hμ : ∀ x (d : Fin N → X), covered q (G.F x) d (integrated (G.F x) d (μ x))) :
    failure G q.L μ N ≤ failureBound q N := by
  exact @NNISPRGap.both_weights Ω E X R _ _ _ _ _ n N G q hs ht hN μ hμ

theorem joint_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    (hN : 100000000000*(n:ℝ)^2 ≤ (N:ℝ)*Real.exp (-L)) :
    failure G L (fun _ => uniformJC E) N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  exact @NNISPRGap.joint_separation Ω E X R _ _ _ _ _ n N G hn L hL hs hN

theorem fixed_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    {μ : Ω → Measure (E → ℝ)} (hμ : ∀ x, prior (μ x)) :
    ∀ᶠ N : ℕ in Filter.atTop, failure G L μ N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  exact @NNISPRGap.fixed_separation Ω E X R _ _ _ _ _ n G hn L hL hs μ hμ

theorem listed (T : Core) (h : validCore T) : shape (indexTree T) = T := by
  exact @NNISPRGap.listed T h

theorem row_index (x : Row) : indexTree (shape x) = x := by
  exact @NNISPRGap.row_index x

theorem extremes : indexTree trap = 9 ∧ indexTree mode = 7 := by
  exact @NNISPRGap.extremes

theorem degree_five : boundary5.card = 4 ∧ 9 ∉ boundary5 := by
  exact @NNISPRGap.degree_five

theorem delete_size (i : Leaf) (x : Row) : (deleteBlock i x).card = 5 := by
  exact @NNISPRGap.delete_size i x

theorem pair_size (c : Cherry) (h : (pairBlock c).Nonempty) : (pairBlock c).card = 3 := by
  exact @NNISPRGap.pair_size c h

theorem columns_valid (x : Row) :
    (∀ e, ∃ i, columns x e i = true) ∧ Function.Injective (columns x) := by
  exact @NNISPRGap.columns_valid x

theorem signals_valid :
    (∀ e, ∃ i, signal e i = true) ∧ Function.Injective signal ∧
      (∀ i, halfUnits i ≤ 3) := by
  exact @NNISPRGap.signals_valid

theorem report_pulse (x : Row) (e : Branch) (t : Letter) :
    report5 x (pulse e t) = pattern (columns x e) t := by
  exact @NNISPRGap.report_pulse x e t

theorem regular_five {D : Classes Observed Split} (ho : D.o = 0) (x : Row) :
    regular 5 D (report5 x) := by
  exact @NNISPRGap.regular_five D ho x

theorem cuts_sum (x : Row) :
    (∑ B : Finset Row, if x ∈ B then cuts5 B else 0) = 1 := by
  exact @NNISPRGap.cuts_sum x

theorem cuts_share (T V : Core) (hT : validCore T) (hV : validCore V)
    (h : leafSPR T V) : share cuts5 (indexTree T) (indexTree V) := by
  exact @NNISPRGap.cuts_share T V hT hV h

theorem concrete_blocks : blocks 5 cuts5 := by
  exact @NNISPRGap.concrete_blocks

theorem score_cut (x : Row) :
    ∑ i : Split, cut5 x i * halfUnits i = 10 + coreScore (shape x) := by
  exact @NNISPRGap.score_cut x

theorem exact_cuts (x y : Row) (i : Split) {u : Observed} (hu : group5 i u) (s : ℝ) :
    cutRealization (report5 x) (report5 y) s (fun _ => s) u (cut5 x i) (cut5 y i) := by
  exact @NNISPRGap.exact_cuts x y i u hu s

theorem edit_five {D : Classes Observed Split} (hD : fiveClasses D)
    {x y : Row} (h : coreScore (shape y) < coreScore (shape x)) (q : Scale 5) :
    edit D q (report5 x) (report5 y) := by
  exact @NNISPRGap.edit_five D hD x y h q

end NNISPRGapChallenge
