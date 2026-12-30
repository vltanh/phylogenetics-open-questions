module

public import MixedTopology

@[expose] public section

namespace MixedTopology
open Finset Filter Topology

theorem race (q : ℝ) (p : ℕ) (hq : 0 < q) (hm : q ≤ 1) :
    0 ≤ stop q p ∧ 0 ≤ perPair q p ∧ stop q p + p * perPair q p = 1 := by
  exact MixedTopology.Proof.race q p hq hm

theorem restricted_pair (q : ℝ) (p : ℕ) (hq : 0 < q) (hm : q ≤ 1) :
    stop q p + ((p:ℝ)-1)*perPair q p*q = q := by
  exact MixedTopology.Proof.restricted_pair q p hq hm

theorem pass_law {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ) (K : I → J → ℝ)
    (a : Law p) (b : ∀ i, Law (K i)) : Law (pass p K) := by
  exact MixedTopology.Proof.pass_law p K a b

theorem push_law {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (p : I → ℝ)
    (f : I → J) (a : Law p) : Law (push p f) := by
  exact MixedTopology.Proof.push_law p f a

theorem mix_law {I : Type*} [Fintype I] (p q : I → ℝ) (h : ℝ) (hp : Law p)
    (hq : Law q) (a : 0 ≤ h) (b : h ≤ 1) : Law (mix h p q) := by
  exact MixedTopology.Proof.mix_law p q h hp hq a b

theorem pair_normalization {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (hp : Law p) (hq : Law q) :
    Law (fun x : I × J => p x.1 * q x.2) := by
  exact MixedTopology.Proof.pair_normalization p q hp hq

theorem duplicate_signal (d q : ℝ) (m : ℕ) (b : Bool) :
    (1-d)*concord q m b + d*(concord q m b/4 + 1/4) =
      1/3 + signal d q m b := by
  exact MixedTopology.Proof.duplicate_signal d q m b

theorem three_way (d q : ℝ) (m : ℕ) :
    (1/3 + signal d q m true) + 2*(1/3 + signal d q m false) = 1 := by
  exact MixedTopology.Proof.three_way d q m

theorem amplitude_positive (d q : ℝ) (m : ℕ) (hd : d ≤ 1)
    (hq : 0 ≤ q) (hm : q < 1) (hp : 0 < m) : 0 < amplitude d q m := by
  exact MixedTopology.Proof.amplitude_positive d q m hd hq hm hp

theorem orientation (d q : ℝ) (m : ℕ) (b : Bool) (hd : d ≤ 1)
    (hq : 0 ≤ q) (hm : q < 1) (hp : 0 < m) :
    0 < signal d q m b ↔ b = true := by
  exact MixedTopology.Proof.orientation d q m b hd hq hm hp

theorem count_ineq (n : ℕ) (hn : 3 ≤ n) :
    (0:ℝ) ≤ outside n ∧ outside n < 3/n ∧ outside n + 3/n ≤ 1 := by
  exact MixedTopology.Proof.count_ineq n hn

theorem pulse_mass (n : ℕ) (h : ℝ) (hn : 3 ≤ n) :
    stay n h + h * outside n + h * 6 / (n*(n-1:ℝ)) = 1 := by
  exact MixedTopology.Proof.pulse_mass n h hn

theorem dominance (n : ℕ) (h : ℝ) (hn : 3 ≤ n) (ha : 0 ≤ h) (hb : h < 1) :
    h * outside n < stay n h := by
  exact MixedTopology.Proof.dominance n h hn ha hb

theorem pulse_step {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ)
    (h : ℝ) (hn : 3 ≤ n) (hm : Rows n M) (x : I → ℝ) (i : I) :
    stay n h * (1/3 + x i) + h * (∑ j, M i j * (1/3 + x j)) +
      h * 2 / (n*(n-1:ℝ)) = 1/3 + pulse n M h x i := by
  exact MixedTopology.Proof.pulse_step n M h hn hm x i

theorem off_bound {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hm : Rows n M) (x : I → ℝ) (i : I)
    (h : ∀ j, |x j| ≤ |x i|) :
    |∑ j, M i j * x j| ≤ outside n * |x i| := by
  exact MixedTopology.Proof.off_bound n M hm x i h

theorem peak {I : Type*} [Fintype I] (x : I → ℝ) (hx : x ≠ 0) :
    ∃ i, 0 < |x i| ∧ ∀ j, |x j| ≤ |x i| := by
  exact MixedTopology.Proof.peak x hx

theorem pulse_ne {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hm : Rows n M) {h : ℝ}
    (ha : 0 ≤ h) (hb : h < 1)
    (x : I → ℝ) (hx : x ≠ 0) : pulse n M h x ≠ 0 := by
  exact MixedTopology.Proof.pulse_ne n M hn hm ha hb x hx

theorem pulse_injective {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hm : Rows n M)
    {h : ℝ} (ha : 0 ≤ h) (hb : h < 1) :
    Function.Injective (pulse n M h) := by
  exact MixedTopology.Proof.pulse_injective n M hn hm ha hb

theorem recover_rate {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hm : Rows n M)
    (x : I → ℝ) (hx : x ≠ 0) (h g : ℝ) (he : pulse n M h x = pulse n M g x) :
    h = g := by
  exact MixedTopology.Proof.recover_rate n M hn hm x hx h g he

theorem panel_injective {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hm : Rows n M)
    {h : ℝ} (ha : 0 ≤ h) (hb : h < 1)
    (t : ℕ) : Function.Injective (fun x => panel n M h x t) := by
  exact MixedTopology.Proof.panel_injective n M hn hm ha hb t

theorem consecutive {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hm : Rows n M) {h g : ℝ}
    (ha : 0 ≤ h) (hb : h < 1)
    (x y : I → ℝ) (hx : x ≠ 0) (t : ℕ)
    (a : panel n M h x t = panel n M g y t)
    (b : panel n M h x (t+1) = panel n M g y (t+1)) : h = g ∧ x = y := by
  exact MixedTopology.Proof.consecutive n M hn hm ha hb x y hx t a b

theorem pulse_gap {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hm : Rows n M) (h : ℝ)
    (a : 0 ≤ h) (b : h < 1)
    (x y : I → ℝ) (i : I) (hi : ∀ j, |x j-y j| ≤ |x i-y i|) :
    (stay n h - h*outside n)*|x i-y i| ≤ |pulse n M h x i - pulse n M h y i| := by
  exact MixedTopology.Proof.pulse_gap n M hn hm h a b x y i hi

theorem panel_gap {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hm : Rows n M) (h : ℝ)
    (a : 0 ≤ h) (b : h < 1)
    (x y : I → ℝ) (t : ℕ) (ε : ℝ)
    (he : ∀ j, |panel n M h x t j - panel n M h y t j| ≤ ε) (i : I) :
    (stay n h - h*outside n)^t * |x i-y i| ≤ ε := by
  exact MixedTopology.Proof.panel_gap n M hn hm h a b x y t ε he i

theorem ratio (d q : ℝ) :
    amplitude d q 2 = amplitude d q 1 * (1+q) := by
  exact MixedTopology.Proof.ratio d q

theorem parameters (d e q r : ℝ) (hd : d ≤ 1) (hq : 0 ≤ q) (hq' : q < 1)
    (a : amplitude d q 1 = amplitude e r 1)
    (b : amplitude d q 2 = amplitude e r 2) : q = r ∧ d = e := by
  exact MixedTopology.Proof.parameters d e q r hd hq hq' a b

theorem recover_topology {I : Type*} {d e q r : ℝ} {T U : I → Bool} {m l : I → ℕ}
    (hd : d ≤ 1) (he : e ≤ 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hm : ∀ i, 0 < m i) (hl : ∀ i, 0 < l i)
    (a : profile d q T m = profile e r U l) : T = U := by
  exact MixedTopology.Proof.recover_topology hd he hq hq' hr hr' hm hl a

theorem profile_ne {I : Type*} [Nonempty I] {d q : ℝ} (T : I → Bool) (m : I → ℕ)
    (hd : d ≤ 1) (hq : 0 ≤ q) (hq' : q < 1) (hm : ∀ i, 0 < m i) :
    profile d q T m ≠ 0 := by
  exact MixedTopology.Proof.profile_ne T m hd hq hq' hm

theorem mixed_inference {I : Type*} [Fintype I] [Nonempty I]
    (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hM : Rows n M) (t : ℕ)
    {d e q r h g : ℝ} {T U : I → Bool} {m l : I → ℕ}
    (hd : d ≤ 1) (he : e ≤ 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hm : ∀ i, 0 < m i) (hl : ∀ i, 0 < l i)
    (ha : 0 ≤ h) (hb : h < 1)
    (a : panel n M h (profile d q T m) t = panel n M g (profile e r U l) t)
    (b : panel n M h (profile d q T m) (t+1) = panel n M g (profile e r U l) (t+1)) :
    h = g ∧ T = U ∧
      (m = l → (∃ i j, m i = 1 ∧ m j = 2) → q = r ∧ d = e) := by
  exact MixedTopology.Proof.mixed_inference n M hn hM t hd he hq hq' hr hr' hm hl ha hb a b

theorem unmix (h : ℝ) (hh : h < 1) (z : ℕ → ℝ) (p u : ℝ) (t : ℕ)
    (e : forward h z p t = forward h z u t) : p = u := by
  exact MixedTopology.Proof.unmix h hh z p u t e

theorem crossed_id (d q : ℝ) :
    9*crossed d q = 1 + d/4 - (amplitude d q 1 - d*(1-q)/8)*(1+q) := by
  exact MixedTopology.Proof.crossed_id d q

theorem crossed_strict {d e q r : ℝ} (hd : 0 ≤ d) (he : e ≤ 1) (hq : q < 1)
    (hr : 0 ≤ r) (hr' : r < 1) (a : amplitude d q 1 = amplitude e r 1)
    (h : d < e) : crossed d q < crossed e r := by
  exact MixedTopology.Proof.crossed_strict hd he hq hr hr' a h

theorem quartet {d e q r : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hd' : d ≤ 1)
    (he' : e ≤ 1) (hq : 0 ≤ q) (hr : 0 ≤ r) (hq' : q < 1) (hr' : r < 1)
    (a : amplitude d q 1 = amplitude e r 1)
    (b : crossed d q = crossed e r) : d = e ∧ q = r := by
  exact MixedTopology.Proof.quartet hd he hd' he' hq hr hq' hr' a b

theorem pulse_repeat {I : Type*} [Fintype I] (M : I → I → ℝ)
    (hm : Rows 3 M) (x : I → ℝ) (h : ℝ) (t : ℕ) (i : I) :
    panel 3 M h x t i = (1-h)^t * x i := by
  exact MixedTopology.Proof.pulse_repeat M hm x h t i

theorem confounding (b : Bool) :
    signal 0 (1/2) 1 b = signal (1/2) (1/5) 1 b := by
  exact MixedTopology.Proof.confounding b

theorem span_one (d q e r : ℝ) (b : Bool)
    (a : (1-3*d/4)*(1-q) = (1-3*e/4)*(1-r)) :
    signal d q 1 b = signal e r 1 b := by
  exact MixedTopology.Proof.span_one d q e r b a

theorem equal_panels {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ) (h : ℝ)
    (T : I → Bool) (t : ℕ) :
    panel n M h (profile 0 (1/2) T (fun _ => 1)) t =
      panel n M h (profile (1/2) (1/5) T (fun _ => 1)) t := by
  exact MixedTopology.Proof.equal_panels n M h T t

theorem iid_total {I : Type*} [Fintype I] (a : I → ℝ) (s : ℕ) :
    (∑ x : Fin s → I, iid a x) = (∑ i, a i)^s := by
  exact MixedTopology.Proof.iid_total a s

theorem iid_law {I : Type*} [Fintype I] (p : I → ℝ) (hp : Law p) (s : ℕ) :
    Law (fun x : Fin s → I => iid p x) := by
  exact MixedTopology.Proof.iid_law p hp s

theorem posterior_law {I J : Type*} [Fintype I] (w : I → ℝ) (p : I → J → ℝ)
    (hw : Law w) (hp : ∀ i j, 0 ≤ p i j) (j : J) (h : 0 < evidence w p j) :
    Law (posterior w p j) := by
  exact MixedTopology.Proof.posterior_law w p hw hp j h

theorem posterior_balance {I J : Type*} [Fintype I] [Fintype J] (w : I → ℝ)
    (p : I → J → ℝ) (hw : Law w) (hp : ∀ i, Law (p i)) :
    Law (evidence w p) ∧ ∀ i j, posterior w p j i * evidence w p j = w i * p i j := by
  exact MixedTopology.Proof.posterior_balance w p hw hp

theorem posterior_best {I J : Type*} [Fintype I] (w : I → ℝ)
    (p : I → J → ℝ) (j : J) (h : 0 < evidence w p j) (i : I) :
    (∀ k, posterior w p j k ≤ posterior w p j i) ↔ ∀ k, w k * p k j ≤ w i * p i j := by
  exact MixedTopology.Proof.posterior_best w p j h i

theorem strict_affinity {I : Type*} [Fintype I] (a b : I → ℝ) (ha : ∑ i, (a i)^2 = (1:ℝ))
    (hb : ∑ i, (b i)^2 = (1:ℝ))
    (hne : a ≠ b) : affinity a b < 1 := by
  exact MixedTopology.Proof.strict_affinity a b ha hb hne

theorem affinity_pow {I : Type*} [Fintype I] (a b : I → ℝ) (s : ℕ) :
    ∑ x : Fin s → I, iid a x * iid b x = affinity a b ^ s := by
  exact MixedTopology.Proof.affinity_pow a b s

theorem risk_bound {I : Type*} [Fintype I] (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (u v : ℝ)
    (hu : 0 < u) (hv : 0 ≤ v) (s : ℕ) :
    competitor a b u v s ≤ (v / u) * affinity a b ^ s := by
  exact MixedTopology.Proof.risk_bound a b ha hb u v hu hv s

theorem risk_limit {I : Type*} [Fintype I] (a b : I → ℝ) (ha : Law (fun i => (a i)^2))
    (hb : Law (fun i => (b i)^2))
    (h1 : ∀ i, 0 ≤ a i) (h2 : ∀ i, 0 ≤ b i) (hne : a ≠ b) (u v : ℝ)
    (hu : 0 < u) (hv : 0 ≤ v) :
    Tendsto (competitor a b u v) atTop (𝓝 0) := by
  exact MixedTopology.Proof.risk_limit a b ha hb h1 h2 hne u v hu hv

end MixedTopology
