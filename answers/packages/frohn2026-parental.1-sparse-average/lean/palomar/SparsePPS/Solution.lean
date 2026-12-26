module

public import SparsePPS

open scoped Classical

public section

namespace SparsePPSChallenge

open SparsePPS Finset

theorem exact_elimination (N : Network) (hN : Valid N) (integer : Bool) (c : ℚ) :
    (∃ a, NativeFeasible N integer a ∧ NativeCost N a ≤ c) ↔
    (∃ p, ReducedFeasible N integer p ∧ ReducedCost N p ≤ c) := by
  exact SparsePPS.exact_elimination N hN integer c

theorem half_integral_optimum (N : Network) (hN : Valid N) :
    ∃ p, ReducedFeasible N false p ∧
      (∀ v ∈ upper N, p v = 0 ∨ p v = (1/2 : ℚ) ∨ p v = 1) ∧
      (∀ q, ReducedFeasible N false q → ReducedCost N p ≤ ReducedCost N q) := by
  exact SparsePPS.half_integral_optimum N hN

theorem additive_bound (N : Network) (hN : Valid N) (f l i : ℚ)
    (hF : FitchMinimum N f) (hL : NativeMinimum N false l) (hI : NativeMinimum N true i) :
    f ≤ l ∧ l ≤ i ∧ i ≤ f + ((hybrids N).card : ℚ) := by
  exact SparsePPS.additive_bound N hN f l i hF hL hI

theorem one_hybrid_sharp : NativeMinimum sharp false 2 ∧ NativeMinimum sharp true 3 := by
  exact SparsePPS.one_hybrid_sharp

theorem average_transfer (prior : FiniteLaw) (draw : ℕ → FiniteLaw)
    (height : ℕ → ℚ) (good : ℕ → ℕ → Bool) (i l a : ℕ → ℕ → ℚ)
    (n r : ℚ) (hn : 0 < n) (hr : 0 ≤ r) (hh : ∀ t ∈ prior.support, 0 ≤ height t)
    (hBad : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then 0 else 1) ≤ 80 * r * height t / n)
    (hRec : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then (max 1 (i t k))⁻¹ else 0) ≤ 16 / n)
    (hScore : ∀ t ∈ prior.support, ∀ k ∈ (draw t).support,
      (i t k = 0 ∨ 1 ≤ i t k) ∧ 0 ≤ l t k ∧ l t k ≤ i t k ∧
      i t k ≤ a t k ∧ a t k ≤ 2 * i t k ∧ i t k - l t k ≤ r ∧
      a t k - i t k ≤ r * (8 * height t + 28)) :
    mean prior (fun t => mean (draw t) (fun k => relative (i t k - l t k) (i t k))) ≤
      (16 * r + 80 * r * mean prior height) / n ∧
    mean prior (fun t => mean (draw t) (fun k => relative (a t k - i t k) (i t k))) ≤
      (16 * r * (8 * mean prior height + 28) + 80 * r * mean prior height) / n := by
  exact SparsePPS.average_transfer prior draw height good i l a n r hn hr hh hBad hRec hScore

theorem native_minima (N : Network) (hN : Valid N) :
    ∃ f l i, FitchMinimum N f ∧ NativeMinimum N false l ∧ NativeMinimum N true i ∧
      f ≤ l ∧ l ≤ i ∧ i ≤ f + ((hybrids N).card : ℚ) := by
  exact SparsePPS.native_minima N hN

theorem relaxed_tree_bound {q : ℕ} (t : Tree q) (z : Belief q) (c : ℚ)
    (h : Relaxed t z c) : (fitch t : ℚ) ≤ c ∧ ((pairing t).1 : ℚ) ≤ c := by
  exact SparsePPS.relaxed_tree_bound t z c h

theorem trace_fitch {q : ℕ} (t : Tree q) (x : Fin q) (c : ℕ) (h : Backtrack t x c) :
    x ∈ states t ∧ c = fitch t := by
  exact SparsePPS.trace_fitch t x c h

theorem valid_count (n r m a : ℕ) (hn : 8 ≤ n) (hr : 8*r ≤ n)
    (hm : n ≤ 2*m) (ha : (m-1)*(m-2*r) ≤ a) :
    (n : ℚ)*n ≤ 16*a := by
  exact SparsePPS.valid_count n r m a hn hr hm ha

theorem retry_weight (total accepted tries : ℕ) (ht : 0 < total) (ha : 0 < accepted)
    (hle : accepted ≤ total) :
    let reject := 1 - (accepted : ℚ)/total
    (∑ i ∈ range tries, reject^i / total) = (1-reject^tries) / accepted ∧
      0 ≤ 1-reject^tries ∧ 1-reject^tries ≤ 1 := by
  exact SparsePPS.retry_weight total accepted tries ht ha hle

theorem pair_probability (q : ℕ) (hq : 2 ≤ q) :
    (1/2 : ℚ) ≤ 1 - 1/(q : ℚ) ∧ 1 - 1/(q : ℚ) ≤ 1 := by
  exact SparsePPS.pair_probability q hq

theorem reciprocal_law (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p : ℚ)
    (hp : 0 < p) (hx : BinomialCount P X k p) :
    mean P (fun z => 1/((X z : ℚ)+1)) = (1-(1-p)^(k+1))/(((k : ℚ)+1)*p) := by
  exact SparsePPS.reciprocal_law P X k p hp hx

theorem paired_bound (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p n cap : ℚ)
    (i e : ℕ → ℚ) (hp : 0 < p) (hp' : p ≤ 1) (hn : 0 < n) (hcap : 0 ≤ cap)
    (hk : n ≤ 4*((k : ℚ)+1)) (hx : BinomialCount P X k p)
    (hs : ∀ z ∈ P.support, (i z = 0 ∨ 1 ≤ i z) ∧ (X z : ℚ) ≤ i z ∧ e z ≤ cap) :
    mean P (fun z => relative (e z) (i z)) ≤ 8*cap/p/n := by
  exact SparsePPS.paired_bound P X k p n cap i e hp hp' hn hcap hk hx hs

theorem sparse_average (K : Insertion) (n H p a b : ℚ) (P : ℕ → FiniteLaw)
    (score err : ℕ → ℕ → ℚ) (d s : ℕ) (hn : 0 < n) (hh : 0 ≤ H) (hp : 0 < p)
    (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : Regular K n H) (hs : K.loss s = 0)
    (h : LabelTest K n p a b P score err) :
    evolve K (fun s => mean (P s) (fun z => relative (err s z) (score s z))) d s ≤
      (8*a/p + (2+8*b/p)*(40*d*H))/n := by
  exact SparsePPS.sparse_average K n H p a b P score err d s hn hh hp hp' ha hb hK hs h

theorem acceptance_probability (n : ℕ) (hn : 4 ≤ n) :
    (2/9 : ℚ) ≤ experiment n (fun _ => 1) := by
  exact SparsePPS.acceptance_probability n hn

theorem height_moment (n : ℕ) (hn : 4 ≤ n) :
    experiment n (fun h => (17/16 : ℚ)^h) ≤ 1+(n : ℚ)^3 := by
  exact SparsePPS.height_moment n hn

theorem accepted_height (n B : ℕ) (hn : 4 ≤ n)
    (hB : 1+(n : ℚ)^3 ≤ (17/16 : ℚ)^B) :
    experiment n (fun h => (h : ℚ)) / experiment n (fun _ => 1) ≤ (B : ℚ) + 72 := by
  exact SparsePPS.accepted_height n B hn hB

theorem experiment_transfer (n B : ℕ) (hn : 4 ≤ n) (hB : 1+(n : ℚ)^3 ≤ (17/16 : ℚ)^B)
    (c d : ℚ) (hd : 0 ≤ d) (risk : ℕ → ℚ)
    (h : ∀ H, risk H ≤ (c+d*H)/n) :
    experiment n risk / experiment n (fun _ => 1) ≤ (c+d*((B : ℚ)+72))/n := by
  exact SparsePPS.experiment_transfer n B hn hB c d hd risk h

theorem fork_test {q : ℕ} (l r : Tree q) (a b : Fin q)
    (ha : a ∈ states l) (hb : b ∈ states l)
    (ha' : a ∈ states (.fork l r)) (hb' : b ∈ states (.fork l r)) :
    a ∈ states r ↔ b ∈ states r := by
  exact SparsePPS.fork_test l r a b ha hb ha' hb'

theorem sibling_bound {q : ℕ} (t : Tree q) (P : FiniteLaw) (hq : 2 ≤ q) (h : SizeLaw t P) :
    massFull q P ≤ 1 / (q : ℚ) ∧
    2*((q : ℚ)-1)/(q : ℚ)^2 ≤ mean P (separates q) := by
  exact SparsePPS.sibling_bound t P hq h

theorem sibling_product {q : ℕ} (d : ℕ) (T : Fin d → Tree q) (P : Fin d → FiniteLaw)
    (hq : 2 ≤ q) (h : ∀ i, SizeLaw (T i) (P i)) :
    (∏ i, (1-mean (P i) (separates q))) ≤ (1-2*((q : ℚ)-1)/(q : ℚ)^2)^d := by
  exact SparsePPS.sibling_product d T P hq h

theorem expected_pairing (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p n : ℚ)
    (i e : ℕ → ℚ) (hp : 0 < p) (hp' : p ≤ 1) (hn : 0 < n)
    (hk : n ≤ 4*((k : ℚ)+1)) (hx : BinomialCount P X k p)
    (hs : ∀ z ∈ P.support, (i z = 0 ∨ 1 ≤ i z) ∧ (X z : ℚ) ≤ i z ∧
        0 ≤ e z ∧ e z ≤ i z) :
    mean P (fun z => relative (e z) (i z)) ≤ (16*mean P e+8)/p/n := by
  exact SparsePPS.expected_pairing P X k p n i e hp hp' hn hk hx hs

theorem expected_average (K : Insertion) (n H p a b : ℚ) (P : ℕ → FiniteLaw)
    (score err : ℕ → ℕ → ℚ) (d s : ℕ) (hn : 0 < n) (hh : 0 ≤ H) (hp : 0 < p)
    (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : Regular K n H) (hs : K.loss s = 0)
    (h₁ : ∀ t, ∀ z ∈ (P t).support, (score t z = 0 ∨ 1 ≤ score t z) ∧
      0 ≤ err t z ∧ err t z ≤ score t z)
    (h₂ : ∀ t, 2*K.loss t ≤ n →
      ∃ (k : ℕ) (X : ℕ → ℕ), n ≤ 4*((k : ℚ)+1) ∧ BinomialCount (P t) X k p ∧
        (∀ z ∈ (P t).support, (X z : ℚ) ≤ score t z) ∧ mean (P t) (err t) ≤ a+b*K.loss t) :
    evolve K (fun t => mean (P t) (fun z => relative (err t z) (score t z))) d s ≤
      ((16*a+8)/p + (2+16*b/p)*(40*d*H))/n := by
  exact SparsePPS.expected_average K n H p a b P score err d s hn hh hp hp' ha hb hK hs h₁ h₂

theorem first_hit (n m s a u : ℚ) (hn : 8 ≤ n) (hm : n ≤ 2*m) (hs : 0 ≤ s)
    (ha : 2*a ≤ 5*n) (hu : s*(m-1) ≤ u) : s*a ≤ 7*u := by
  exact SparsePPS.first_hit n m s a u hn hm hs ha hu

theorem stopped_transfer (K : Insertion) (n H a b c early rate : ℚ)
    (f touch late : ℕ → ℚ) (d start : ℕ) (hn : 0 < n) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hK : Regular K n H) (hs : K.loss start = 0) (ht : touch start = 0)
    (hl : late start = 0) (hcap : ∀ s, touch s ≤ early + late s)
    (hcost : ∀ s, f s ≤ (a+b*touch s+c*K.loss s)/n)
    (hcharge : ∀ s, evolve K K.loss 1 s + 7*touch s ≤ K.loss s + 7*evolve K touch 1 s)
    (hlate : ∀ s, evolve K late 1 s ≤ late s + rate) :
    evolve K f d start ≤ (a + (b+7*c)*(early+d*rate))/n := by
  exact SparsePPS.stopped_transfer K n H a b c early rate f touch late d start hn hb hc hK hs ht hl hcap hcost hcharge hlate

theorem cohort_size (P : FiniteLaw) (n i : ℚ) (j size : ℕ → ℚ)
    (hi : 0 < i) (hin : i ≤ n) (hj : ∀ k ∈ P.support, 1 ≤ j k)
    (hm : mean P (fun k => (j k - 1 - i/2)^2) ≤ 27*i/8)
    (he : mean P size ≤ 1 + n*mean P (fun k => 1/j k)) :
    mean P size ≤ 59*n/i := by
  exact SparsePPS.cohort_size P n i j size hi hin hj hm he

theorem harmonic_transfer (P : FiniteLaw) (n r a b c : ℚ)
    (risk : ℕ → ℚ) (mass : ℕ → ℕ → ℚ) (late : Finset ℕ)
    (hn : 0 < n) (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ i ∈ late, mean P (mass i) ≤ 118*n/i)
    (hf : ∀ k ∈ P.support, risk k ≤
      (a+(b+7*c)*(2*r+r*(160/n)*(∑ i ∈ late, mass i k)))/n) :
    mean P risk ≤ (a+(b+7*c)*(2*r+18880*r*(∑ i ∈ late, 1/(i : ℚ))))/n := by
  exact SparsePPS.harmonic_transfer P n r a b c risk mass late hn hr hb hc hm hf

theorem sublinear_rate (P : FiniteLaw) (n a b c : ℚ) (r : ℕ)
    (K : ℕ → Insertion) (H : ℕ → ℚ) (f touch late mass : ℕ → ℕ → ℚ)
    (cohorts : Finset ℕ) (hn : 0 < n) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ i ∈ cohorts, mean P (mass i) ≤ 118*n/i)
    (hK : ∀ k ∈ P.support, Regular (K k) n (H k))
    (h₀ : ∀ k ∈ P.support, (K k).loss 0 = 0 ∧ touch k 0 = 0 ∧ late k 0 = 0)
    (hcap : ∀ k ∈ P.support, ∀ s, touch k s ≤ 2*r + late k s)
    (hcost : ∀ k ∈ P.support, ∀ s,
      f k s ≤ (a+b*touch k s+c*(K k).loss s)/n)
    (hcharge : ∀ k ∈ P.support, ∀ s,
      evolve (K k) (K k).loss 1 s + 7*touch k s ≤ (K k).loss s + 7*evolve (K k) (touch k) 1 s)
    (hlate : ∀ k ∈ P.support, ∀ s,
      evolve (K k) (late k) 1 s ≤ late k s + (160/n)*(∑ i ∈ cohorts, mass i k)) :
    mean P (fun k => evolve (K k) (f k) r 0) ≤
      (a+(b+7*c)*(2*r+18880*r*(∑ i ∈ cohorts, 1/(i : ℚ))))/n := by
  exact SparsePPS.sublinear_rate P n a b c r K H f touch late mass cohorts hn hb hc hm hK h₀ hcap hcost hcharge hlate

end SparsePPSChallenge
