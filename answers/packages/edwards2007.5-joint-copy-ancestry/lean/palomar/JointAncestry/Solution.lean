module

public import JointAncestry.Clusters
public import JointAncestry.Inheritance
public import JointAncestry.Comparison

@[expose] public section
namespace JointAncestryChallenge
open JointAncestry
open scoped Classical

theorem avg_bind {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X)
    (K : X → Law Y) (f : Y → ℝ) :
    avg (bind p K) f = avg p (fun x => avg (K x) f) := by
  exact JointAncestry.avg_bind p K f

theorem avg_push {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X)
    (g : X → Y) (f : Y → ℝ) :
    avg (push p g) f = avg p (fun x => f (g x)) := by
  exact JointAncestry.avg_push p g f

theorem observed_law {S Y : Type*} [Fintype S] [Fintype Y]
    (p : Law (Genome S)) (m : Law (S → Bool)) (t : List (Law (Routing S)))
    (readout : Genome S → Y) (y : Y) :
    (push (census p m t) readout).prob y =
      ∑ g, if readout g = y then (census p m t).prob g else 0 := by
  exact JointAncestry.observed_law p m t readout y

theorem extract_linked {S A : Type*} (i : A) (g : Panel S A) (u : Routing S)
    (b : A → S → Bool) :
    extract i (linked g u b) = transmit (extract i g) u (b i) := by
  exact JointAncestry.extract_linked i g u b

theorem marker_law {S A : Type*} [Fintype S] [Fintype A] (i : A) (p : Law (Panel S A))
    (m : Law (A → S → Bool)) (t : List (Law (Routing S))) (f : Genome S → ℝ) :
    avg (panelLaw p m t) (fun g => f (extract i g)) =
      avg (census (push p (extract i)) (push m (fun b => b i)) t) f := by
  exact JointAncestry.marker_law i p m t f

section
attribute [local instance 2500] Classical.propDecidable

theorem untouched_parent {I C : Type*} (v : I → I) (e : Events I C)
    (s : I × C) (h : untouched e s) : jointMap v e s = vertical v s := by
  exact JointAncestry.untouched_parent v e s h

theorem preserve_marker {I C : Type*} [Fintype I] [Fintype C] (k : C)
    (p : Law (I → I)) : keeps (marked k) (push p vertical) := by
  exact JointAncestry.preserve_marker k p

theorem event_coverage {I C X : Type*} [Fintype I] [Fintype C] [Fintype X]
    (k : C) (p : Law (I → I)) (w : (I → I) → Law X)
    (e : (I → I) → X → Events I C) (c : ℝ)
    (h : ∀ (v : I → I) (s : I × C), s ∈ marked k → ∀ t ∈ marked k,
      c ≤ avg (w v) (fun z => if untouched (e v z) s ∧ untouched (e v z) t then 1 else 0)) :
    covers (marked k) c (push p vertical)
      (bind p (fun v => push (w v) (fun z => jointMap v (e v z)))) := by
  exact JointAncestry.event_coverage k p w e c h

theorem shared_schedule {I C : Type*} [Fintype I] [Fintype C] (k : C)
    (t : List (Law (I → I))) (x y : I) (ρ : ℝ) (d : ℕ) (h : shared ρ t x y d) :
    schedule ρ (t.map (fun p => push p vertical)) (x,k) (y,k) d := by
  exact JointAncestry.shared_schedule k t x y ρ d h

end

theorem transmit_spin {S : Type*} (g : Genome S) (u : Routing S)
    (b : S → Bool) (i : S) :
    spin (transmit g u b i) = spin ((u i).bind g) * signBit (b i) := by
  exact JointAncestry.transmit_spin g u b i

theorem pair_step {S : Type*} [Fintype S] (p : Law (Genome S))
    (r : Law (Routing S)) (m : Law (S → Bool)) (q : ℝ) (h : mutation m q)
    (i j : S) :
    pair (offspring p r m) i j = update q r (pair p) i j := by
  exact JointAncestry.pair_step p r m q h i j

theorem pair_recursion {S : Type*} [Fintype S] (p : Law (Genome S))
    (m : Law (S → Bool)) (q : ℝ) (h : mutation m q)
    (t : List (Law (Routing S))) :
    pair (census p m t) = moments q (pair p) t := by
  exact JointAncestry.pair_recursion p m q h t

theorem moments_bounded {S : Type*} [Fintype S] (q : ℝ) (h : 0 ≤ q) (u : q ≤ 1)
    (M : S → S → ℝ) (hm : bounded M) (t : List (Law (Routing S))) :
    bounded (moments q M t) := by
  exact JointAncestry.moments_bounded q h u M hm t

theorem posterior_law {T X : Type*} [Fintype T] [Fintype X] (prior : Law T)
    (sample : T → Law X) (n : ℕ) (xs : Fin n → X)
    (h : 0 < evidence prior sample n xs) :
    (∀ t, 0 ≤ posterior prior sample n xs t) ∧
    (∑ t, posterior prior sample n xs t) = 1 ∧
    (∀ t, evidence prior sample n xs * posterior prior sample n xs t =
      prior.prob t * (∏ i, (sample t).prob (xs i))) := by
  exact JointAncestry.posterior_law prior sample n xs h

theorem affinity_strict {X : Type*} [Fintype X] (p r : Law X)
    (h : ∃ x, p.prob x ≠ r.prob x) :
    0 ≤ affinity p r ∧ affinity p r < 1 := by
  exact JointAncestry.affinity_strict p r h

theorem affinity_product {X : Type*} [Fintype X] (p r : Law X) (n : ℕ) :
    affinity (independent p n) (independent r n) = (affinity p r)^n := by
  exact JointAncestry.affinity_product p r n

theorem comparison {X : Type*} [Fintype X] (p r : Law X) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) :
    risk (independent p n) (outranks p r a b n) ≤ Real.sqrt (b/a) * (affinity p r)^n := by
  exact JointAncestry.comparison p r a b ha hb n

theorem surviving {S : Type*} [Fintype S] (V : Set S) (M : S → S → ℝ)
    (h : founder V M) (q : ℝ) (t : List (Law (Routing S)))
    (hk : ∀ r ∈ t, keeps V r) (x : S) (hx : x ∈ V) : moments q M t x x = 1 := by
  exact JointAncestry.surviving V M h q t hk x hx

theorem waiting_moment {S : Type*} [Fintype S] (V : Set S) (M : S → S → ℝ)
    (h : founder V M) (q ρ : ℝ) (t : List (Law (Routing S)))
    (hk : ∀ r ∈ t, keeps V r) (x y : S) (hx : x ∈ V) (hy : y ∈ V)
    (d : ℕ) (hs : schedule ρ t x y d) :
    moments q M t x y = reference q ρ t.length d := by
  exact JointAncestry.waiting_moment V M h q ρ t hk x y hx hy d hs

theorem reference_bounds (q ρ : ℝ) (h : 0 ≤ q) (hu : q ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (n d : ℕ) :
    0 ≤ reference q ρ n d ∧ reference q ρ n d ≤ q := by
  exact JointAncestry.reference_bounds q ρ h hu hr hr' n d

theorem reference_gap (q ρ : ℝ) (h : 0 ≤ q) (hu : q ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (n d e : ℕ) (hd : d < n) (he : d < e) :
    q^(d+1)*ρ*(1-q) ≤ reference q ρ n d - reference q ρ n e := by
  exact JointAncestry.reference_gap q ρ h hu hr hr' n d e hd he

theorem pair_minorization {S : Type*} [Fintype S] (V : Set S) (c : ℝ)
    (p a : Law (Routing S)) (h : covers V c p a) (x y : S)
    (hx : x ∈ V) (hy : y ∈ V) (F : Option S → Option S → ℝ)
    (hf : ∀ i j, 0 ≤ F i j) :
    c * avg p (fun u => F (u x) (u y)) ≤ avg a (fun u => F (u x) (u y)) := by
  exact JointAncestry.pair_minorization V c p a h x y hx hy F hf

theorem perturbation {S : Type*} [Fintype S] (V : Set S) (c q : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (M : S → S → ℝ) (hm : bounded M) (r a : List (Law (Routing S)))
    (h : faithful V c r a) :
    betweenOn V (c^r.length) (moments q M r) (moments q M a) := by
  exact JointAncestry.perturbation V c q hc hc' hq hq' M hm r a h

theorem pair_advantage {S : Type*} [Fintype S] (V : Set S) (c q ρ : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (p : Law (Genome S)) (hm : bounded (pair p)) (hf : founder V (pair p))
    (m : Law (S → Bool)) (hs : mutation m q)
    (r a : List (Law (Routing S))) (h : faithful V c r a)
    (x y z : S) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (d e : ℕ) (hd : d < r.length) (he : d < e)
    (near : schedule ρ r x y d) (far : schedule ρ r x z e) :
    gap q ρ c r.length d ≤ pair (census p m a) x y - pair (census p m a) x z := by
  exact JointAncestry.pair_advantage V c q ρ hc hc' hq hq' hp hp' p hm hf m hs r a h x y z hx hy hz d e hd he near far

theorem likelihood_factorization {X : Type*} [Fintype X] (p : Law X) (n : ℕ)
    (f : X → ℝ) :
    avg (independent p n) (fun xs => ∏ i, f (xs i)) = (avg p f)^n := by
  exact JointAncestry.likelihood_factorization p n f

theorem exponential_bound {X : Type*} [Fintype X] (p : Law X) (f : X → ℝ)
    (hb : ∀ x, |f x| ≤ 2) (d : ℝ) (hd : 0 < d) (hu : d ≤ 2) (h : d ≤ avg p f) :
    avg p (fun x => Real.exp (-(d/8) * f x)) ≤ Real.exp (-(d^2/16)) := by
  exact JointAncestry.exponential_bound p f hb d hd hu h

theorem tail {X : Type*} [Fintype X] (p : Law X) (f : X → ℝ)
    (hb : ∀ x, |f x| ≤ 2) (d : ℝ) (hd : 0 < d) (hu : d ≤ 2) (h : d ≤ avg p f)
    (n : ℕ) :
    risk (independent p n) (underestimate f n) ≤ Real.exp (-((n : ℝ)*d^2/16)) := by
  exact JointAncestry.tail p f hb d hd hu h n

theorem risk_union {X I : Type*} [Fintype X] [Fintype I] (p : Law X)
    (bad : I → X → Prop) (u : ℝ) (h : ∀ i, risk p (bad i) ≤ u) :
    risk p (fun x => ∃ i, bad i x) ≤ (Fintype.card I : ℝ) * u := by
  exact JointAncestry.risk_union p bad u h

theorem contrast_mean {S : Type*} [Fintype S] (p : Law (Genome S)) (x y z : S) :
    avg p (contrast x y z) = pair p x y - pair p x z := by
  exact JointAncestry.contrast_mean p x y z

theorem contrast_bound {S : Type*} (x y z : S) (g : Genome S) : |contrast x y z g| ≤ 2 := by
  exact JointAncestry.contrast_bound x y z g

theorem recovery {S I : Type*} [Fintype S] [Fintype I] (V : Set S) (c q ρ : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (p : Law (Genome S)) (hm : bounded (pair p)) (hf : founder V (pair p))
    (m : Law (S → Bool)) (hs : mutation m q)
    (r a : List (Law (Routing S))) (h : faithful V c r a)
    (x y z : I → S) (hx : ∀ i, x i ∈ V) (hy : ∀ i, y i ∈ V) (hz : ∀ i, z i ∈ V)
    (d e : I → ℕ) (hd : ∀ i, d i < r.length) (he : ∀ i, d i < e i)
    (near : ∀ i, schedule ρ r (x i) (y i) (d i)) (far : ∀ i, schedule ρ r (x i) (z i) (e i))
    (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 2) (hg : ∀ i, δ ≤ gap q ρ c r.length (d i)) (n : ℕ) :
    risk (independent (census p m a) n)
      (fun gs => ∃ i, underestimate (contrast (x i) (y i) (z i)) n gs) ≤
        (Fintype.card I : ℝ) * Real.exp (-((n : ℝ)*δ^2/16)) := by
  exact JointAncestry.recovery V c q ρ hc hc' hq hq' hp hp' p hm hf m hs r a h x y z hx hy hz d e hd he near far δ hδ hu hg n

theorem decode_exact {X : Type*} (H : X → X → Set X) (h : Resolved H)
    (s : X → X → ℝ) (hs : ∀ x y, s x y = s y x)
    (w : ∀ x y z, x ≠ y → z ∉ H x y → s x z < s x y) : decode s = H := by
  exact JointAncestry.decode_exact H h s hs w

theorem cluster_risk {S X : Type*} [Fintype S] [Fintype X]
    (H : X → X → Set X) (hh : Resolved H) (f : X → S) (V : Set S) (hf : ∀ x, f x ∈ V)
    (c q ρ : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (p : Law (Genome S)) (hm : bounded (pair p)) (hi : founder V (pair p))
    (m : Law (S → Bool)) (hs : mutation m q)
    (r a : List (Law (Routing S))) (h : faithful V c r a)
    (d : X → X → ℕ) (hd : ∀ x y, x ≠ y → d x y < r.length)
    (ht : ∀ x y, x ≠ y → schedule ρ r (f x) (f y) (d x y))
    (hw : ∀ x y z, x ≠ y → z ∉ H x y → d x y < d x z)
    (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 2)
    (hg : ∀ x y, x ≠ y → δ ≤ gap q ρ c r.length (d x y)) (n : ℕ) :
    risk (independent (census p m a) n) (fun gs => decode (score f n gs) ≠ H) ≤
      (Fintype.card (contests H) : ℝ) * Real.exp (-((n : ℝ)*δ^2/16)) := by
  exact JointAncestry.cluster_risk H hh f V hf c q ρ hc hc' hq hq' hp hp' p hm hi m hs r a h d hd ht hw δ hδ hu hg n

end JointAncestryChallenge
