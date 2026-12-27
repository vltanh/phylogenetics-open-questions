module
public import CompleteMDC.Reduction
public section

namespace CompleteMDCChallenge
open CompleteMDC Finset Real Filter Topology
open scoped Classical
theorem positive (f g : ℝ → ℝ) (zero : f 0 = 0)
    (der : ∀ x, 0 ≤ x → x < 1 → HasDerivAt f (g x) x)
    (slope : ∀ x, 0 ≤ x → x < 1 → 0 ≤ g x)
    (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) : 0 ≤ f t :=
  CompleteMDC.positive f g zero der slope t ht hi

theorem slopeBound (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) :
    0 ≤ (log (1+t)-log (1-t))/2 - (t+t^3/3+t^5/5) :=
  CompleteMDC.slopeBound t ht hi

theorem entropyBound (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) :
    series t / 2 ≤ entropy t :=
  CompleteMDC.entropyBound t ht hi

theorem lower (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) :
    5/7 * series t ≤ entropy t / log 2 :=
  CompleteMDC.lower t ht hi

theorem scale (k N d : ℝ) (pk : 0 < k) (le : k ≤ N) (pd : 0 ≤ d) :
    N * series (d/N) ≤ k * series (d/k) :=
  CompleteMDC.scale k N d pk le pd

theorem difference (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a+b)*entropy ((a-b)/(a+b)) =
      (a+b)*log 2 + a*log a + b*log b - (a+b)*log (a+b) :=
  CompleteMDC.difference a b ha hb

theorem localCost (n a b : ℝ) (hn : 1024 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    target n a + target n b + cost n (a+b) - target n (a+b) =
      (1+1/(4*(n-1)))*((a+b)*entropy ((a-b)/(a+b))/log 2) -
        (a-b)^2/(4*(n-1)) :=
  CompleteMDC.localCost n a b hn ha hb

theorem globalScale (n a b : ℝ) (hn : 1024 ≤ n) (hb : 0 < b) (order : b ≤ a)
    (cap : a+b ≤ 2*n) :
    n^2/(n-1)*gap ((a-b)/(2*n)) ≤
      target n a + target n b + cost n (a+b) - target n (a+b) :=
  CompleteMDC.globalScale n a b hn hb order cap

theorem powers (t : ℝ) :
    gap t = 17/40*t^2 + 19/80*t^4 + 19/200*t^6 :=
  CompleteMDC.powers t

theorem gapMono (x y : ℝ) (hx : 0 ≤ x) (le : x ≤ y) :
    gap x ≤ gap y :=
  CompleteMDC.gapMono x y hx le

theorem certificate (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) :
    ((1+z)/2)^2 / 2 * excess ((1+z)/2) + 1/400 ≤ gap z :=
  CompleteMDC.certificate z lo hi

theorem small (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1/2) : excess x ≤ -(1/8) :=
  CompleteMDC.small x lo hi

theorem gapOne (n a b : ℝ) (hn : 1024 ≤ n) (h : b+1 ≤ a) :
    margin n ≤ n^2/(n-1)*gap ((a-b)/(2*n)) :=
  CompleteMDC.gapOne n a b hn h

theorem smallPenalty (n k : ℝ) (hn : 1024 ≤ n) (hk : 0 ≤ k) (cap : k ≤ n)
    (p : ℕ) (v : ℝ) (h : admissible n k p v) :
    0 ≤ penalty n k v ∧ (p ≠ 0 → margin n ≤ penalty n k v) :=
  CompleteMDC.smallPenalty n k hn hk cap p v h

theorem largePenalty (n a b : ℝ) (hn : 1024 ≤ n) (large : n < a)
    (hb : 0 < b) (diff : b+1 ≤ a) (cap : a+b ≤ 2*n) (p : ℕ) (v : ℝ) (h : admissible n a p v) :
    margin n ≤ n^2/(n-1)*gap ((a-b)/(2*n)) + penalty n a v :=
  CompleteMDC.largePenalty n a b hn large hb diff cap p v h

theorem sameSize (n a : ℝ) (hn : 1024 ≤ n) (ha : 0 < a) :
    target n a + target n a + cost n (a+a) - target n (a+a) = 0 :=
  CompleteMDC.sameSize n a hn ha

theorem obstacle (n a b : ℝ) (hn : 1024 ≤ n) (hb : 0 < b) (order : b ≤ a)
    (step : a = b ∨ b+1 ≤ a) (cap : a+b ≤ 2*n)
    (p q : ℕ) (v w : ℝ) (h : admissible n a p v) (g : admissible n b q w)
    (bad : ¬tight p q a b) :
    margin n ≤ target n a + target n b + cost n (a+b) - target n (a+b) +
      penalty n a v + penalty n b w :=
  CompleteMDC.obstacle n a b hn hb order step cap p q v w h g bad

theorem split (n : ℝ) (a b : ℕ) (hn : 1024 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (cap : (a:ℝ)+b ≤ 2*n)
    (p q : ℕ) (v w : ℝ) (h : admissible n a p v) (g : admissible n b q w) :
    let d := ideal n a + ideal n b + ((a:ℝ)-1-v) + ((b:ℝ)-1-w) - ideal n ((a:ℝ)+b)
    (a=b ∧ p=0 ∧ q=0 ∧ d=0) ∨ margin n ≤ d :=
  CompleteMDC.split n a b hn ha hb cap p q v w h g

theorem leaves {A : Type} (t : CompleteMDC.Tree A) : 0 < size t :=
  CompleteMDC.leaves t

theorem rigidity {A : Type} (n : ℝ) (hn : 1024 ≤ n) (p : CompleteMDC.Tree A → ℕ) (v : CompleteMDC.Tree A → ℝ)
    (t : CompleteMDC.Tree A) (cap : (size t : ℝ) ≤ 2*n) (h : validData n p v t) :
    (disciplined p t ∧ proper v t = ideal n (size t)) ∨
      ideal n (size t) + margin n ≤ proper v t :=
  CompleteMDC.rigidity n hn p v t cap h

theorem optimal {A : Type} (n : ℝ) (hn : 1024 ≤ n) (p : CompleteMDC.Tree A → ℕ) (v : CompleteMDC.Tree A → ℝ)
    (t : CompleteMDC.Tree A) (h : validData n p v t) (ok : disciplined p t) :
    proper v t = ideal n (size t) :=
  CompleteMDC.optimal n hn p v t h ok

theorem perfect {A : Type} (p : CompleteMDC.Tree A → ℕ) (t : CompleteMDC.Tree A) (h : disciplined p t) : uniform t :=
  CompleteMDC.perfect p t h

theorem perfectCost (n k : ℝ) (h : ℕ) (hk : k = 2^h) :
    ideal n k = (1+1/(4*(n-1)))*k*h - k*(k-1)/(4*(n-1))-2*(k-1) :=
  CompleteMDC.perfectCost n k h hk

theorem triangular (D : Finset ℕ) :
    2 * (∑ i ∈ D, ∑ j ∈ D, if i ≤ j then (1:ℝ) else 0) =
      D.card * ((D.card:ℝ)+1) :=
  CompleteMDC.triangular D

theorem rotation (D : Finset ℕ) (T : ℕ) (fail : D.card < T)
    (runs : ℕ → ℝ)
    (ends : ∀ i ∈ D, runs i ≤ ∑ j ∈ D, if i ≤ j then (1:ℝ) else 0) :
    (∑ i ∈ D, runs i) / T ≤ (D.card:ℝ)/2 :=
  CompleteMDC.rotation D T fail runs ends

theorem draw (m r i : ℝ) (hm : 0 < m) (hi : 0 ≤ i) (bound : i < m) (le : r ≤ m)
    (hr : 0 ≤ r) : 0 ≤ max (r-i) 0/(m-i) ∧ max (r-i) 0/(m-i) ≤ r/m :=
  CompleteMDC.draw m r i hm hi bound le hr

theorem sample (m r x : ℝ) (hm : 5 ≤ m) (hr : 0 ≤ r) (hx : r/m ≤ x)
    (hi : x ≤ 1) :
    (∏ i ∈ range 5, max (r-i) 0/(m-i)) ≤ x^5 :=
  CompleteMDC.sample m r x hm hr hx hi

theorem prefixBound (m r x y : ℝ) (hm : 400 ≤ m) (hr : 0 ≤ r) (hx : r/m ≤ x)
    (hi : x ≤ 1)
    (first : y ≤ 4*(r/m) + (∏ i ∈ range 5, max (r-i) 0/(m-i))*(r/2)) :
    y ≤ r*(1/100 + x^5/2) :=
  CompleteMDC.prefixBound m r x y hm hr hx hi first

theorem blockCounts (n a b : ℝ) (hn : 1024 ≤ n) :
    let A := a*(a-1)/(n*(n-1))
    let B := b*(b-1)/(n*(n-1))
    n/2 * ((A+B)/2) = base n a b ∧
    n/2 * ((A*(b/n)+B*(a/n))/2) = mixed n a b*((a+b-2)/(2*n)) ∧
    n/2 * (A*B) = mixed n a b*((a-1)*(b-1)/(n*(n-1))) :=
  CompleteMDC.blockCounts n a b hn

theorem quartetBound (n a b : ℝ) (hn : 1024 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (cap : a+b ≤ 2*n) :
    (a-1)*(b-1)/(n*(n-1)) ≤ ((a+b)/(2*n))^2 :=
  CompleteMDC.quartetBound n a b hn ha hb cap

theorem aggregate {I : Type} [Fintype I] (r y : I → ℝ) (m x : ℝ)
    (hm : 400 ≤ m) (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, r i/m ≤ x) (hi : x ≤ 1)
    (tails : ∀ i, y i ≤ 4*(r i/m) +
      (∏ j ∈ range 5, max (r i-j) 0/(m-j))*(r i/2)) :
    (∑ i, y i)/Fintype.card I ≤ (∑ i, r i)/Fintype.card I * (1/100+x^5/2) :=
  CompleteMDC.aggregate r y m x hm hr hx hi tails

theorem mixture (n a b t q y : ℝ) (hn : 1024 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (cap : a+b ≤ 2*n)
    (triples : t = mixed n a b*((a+b-2)/(2*n)))
    (complete : q = mixed n a b*((a-1)*(b-1)/(n*(n-1))))
    (tails : y ≤ q*(1/100 + ((a+b)/(2*n))^5/2)) :
    base n a b + t + q + y ≤
      nominal n (a+b) + a*b/(2*(n-1))*excess ((a+b)/(2*n)) :=
  CompleteMDC.mixture n a b t q y hn ha hb cap triples complete tails

theorem cladeData (n : ℝ) (a b : ℕ) (t q y : ℝ)
    (hn : 1024 ≤ n) (cap : (a:ℝ)+b ≤ 2*n)
    (triples : t = mixed n a b*(((a:ℝ)+b-2)/(2*n)))
    (complete : q = mixed n a b*(((a:ℝ)-1)*((b:ℝ)-1)/(n*(n-1))))
    (pos : 0 ≤ y) (tails : y ≤ q*(1/100 + ((a+b)/(2*n))^5/2)) :
    admissible n (a+b) (a*b) (base n a b + t + q + y) :=
  CompleteMDC.cladeData n a b t q y hn cap triples complete pos tails

theorem inside {A : Type} [DecidableEq A] (g : CompleteMDC.Tree A) (C : Finset A) (h : support g ⊆ C) :
    lineages C g = 1 :=
  CompleteMDC.inside g C h

theorem count {A : Type} [DecidableEq A] (g : CompleteMDC.Tree A) (C : Finset A) :
    copies C g = lineages C g + joins C g :=
  CompleteMDC.count g C

theorem visible {A : Type} [DecidableEq A] (g : CompleteMDC.Tree A) (C : Finset A) (h : 0 < copies C g) :
    0 < lineages C g :=
  CompleteMDC.visible g C h

theorem extra {A : Type} [DecidableEq A] (g : CompleteMDC.Tree A) (C : Finset A) (k : ℕ) (pk : 0 < k) (h : copies C g = k) :
    ((lineages C g - 1 : ℕ) : ℝ) = (k:ℝ)-1-joins C g :=
  CompleteMDC.extra g C k pk h

theorem perEdge {A : Type} [DecidableEq A] {I : Type} [Fintype I] [Nonempty I] (g : I → CompleteMDC.Tree A) (s : CompleteMDC.Tree A)
    (h : ∀ i, copies (support s) (g i) = size s) :
    (∑ i, ((lineages (support s) (g i) - 1 : ℕ) : ℝ)) =
      Fintype.card I * ((size s : ℝ)-1-average g s) :=
  CompleteMDC.perEdge g s h

theorem profile {A : Type} [DecidableEq A] {I : Type} [Fintype I] [Nonempty I] (g : I → CompleteMDC.Tree A) (s : CompleteMDC.Tree A)
    (h : ∀ i, complete (g i) s) :
    (∑ i, (score (g i) s : ℝ)) = Fintype.card I * proper (average g) s :=
  CompleteMDC.profile g s h

theorem pathLengths {A : Type} [DecidableEq A] (g s : CompleteMDC.Tree A) (h : complete g s) :
    score g s + edgeSum (fun C => joins C g) s + 2*(size s-1) = levels s :=
  CompleteMDC.pathLengths g s h

theorem crossings {A : Type} [DecidableEq A] (g : CompleteMDC.Tree A) (C : Finset A) (miss : ¬support g ⊆ C) (xs : List A) :
    joins C (graft g (singles xs)) = joins C g :=
  CompleteMDC.crossings g C miss xs

theorem edgeEq {A : Type} [DecidableEq A] (s : CompleteMDC.Tree A) (f g : Finset A → ℕ) (same : ∀ C ∈ allEdges s, f C = g C) :
    edgeSum f s = edgeSum g s :=
  CompleteMDC.edgeEq s f g same

theorem signal {A : Type} [DecidableEq A] (s : CompleteMDC.Tree A) (u v z : A) (xs : List A)
    (mixedEdge : ∀ C ∈ allEdges s, ¬({u,v,z} : Finset A) ⊆ C)
    (g : CompleteMDC.Tree A)
    (form : g = graft (.fork (.fork (.leaf u) (.leaf v)) (.leaf z)) (singles xs))
    (all : complete g s) :
    score g s + depth s {u,v} + 2*(size s-1) = levels s :=
  CompleteMDC.signal s u v z xs mixedEdge g form all

theorem cardinality (n m : ℝ) (hn : 1024 ≤ n) (half : m = n/2) :
    n^6 ≤ 2*(n-1)^2*m*m*(m-1)*(m-2)*(m-3)*(m-4)*(m-5) :=
  CompleteMDC.cardinality n m hn half

theorem dominate (n W m h K : ℝ) (hn : 1024 ≤ n) (hW : n^6 ≤ W)
    (hm : 0 ≤ m) (simple : m ≤ n^2) (hh : h+1 ≤ 2*n)
    (rangeK : K ≤ 2*h*m) :
    m*(2*n*(h+1) - 2*(2*n-1) - (h+1)) + K/2 < W*margin n :=
  CompleteMDC.dominate n W m h K hn hW hm simple hh rangeK

theorem decideProfile {A : Type} [DecidableEq A] {I : Type} [Fintype I] [Nonempty I]
    (g : I → CompleteMDC.Tree A) (s : CompleteMDC.Tree A) (p : CompleteMDC.Tree A → ℕ)
    (n extraCost offset : ℝ) (d K : ℕ) (hn : 1024 ≤ n)
    (total : (size s : ℝ) = 2*n)
    (all : ∀ i, complete (g i) s) (data : validData n p (average g) s)
    (pos : 0 ≤ extraCost)
    (signalCost : disciplined p s → extraCost = offset + d)
    (sep : offset + ((K/2 : ℕ):ℝ) < Fintype.card I * margin n) :
    (∑ i, (score (g i) s : ℝ)) + extraCost ≤
      Fintype.card I * ideal n (2*n) + offset + ((K/2 : ℕ):ℝ) ↔
      disciplined p s ∧ 2*d ≤ K :=
  CompleteMDC.decideProfile g s p n extraCost offset d K hn total all data pos signalCost sep

theorem height {A : Type} (t : CompleteMDC.Tree A) (u : uniform t) :
    ∃ h : ℕ, size t = 2^h ∧ levels t = size t*h :=
  CompleteMDC.height t u

theorem linearDepth {A : Type} (t : CompleteMDC.Tree A) (h : ℕ) :
    size t*(h+1) ≤ levels t + 2^h ∧
    (size t*(h+1) = levels t + 2^h →
      size t ≤ 2^h ∧ (size t = 2^h → uniform t)) :=
  CompleteMDC.linearDepth t h

theorem minimize {A : Type} (t : CompleteMDC.Tree A) (h : ℕ) (n : size t = 2^h) :
    size t*h ≤ levels t ∧ (size t*h = levels t ↔ uniform t) :=
  CompleteMDC.minimize t h n

theorem supportGrows {A : Type} [DecidableEq A] (g : CompleteMDC.Tree A) (l : List (CompleteMDC.Tree A)) : support g ⊆ support (graft g l) :=
  CompleteMDC.supportGrows g l

theorem addition {A : Type} [DecidableEq A] (g : CompleteMDC.Tree A) (l : List (CompleteMDC.Tree A)) (C : Finset A)
    (miss : ¬support g ⊆ C) :
    lineages C (graft g l) = lineages C g + load l C :=
  CompleteMDC.addition g l C miss

theorem graftScore {A : Type} [DecidableEq A] (g s : CompleteMDC.Tree A) (l : List (CompleteMDC.Tree A))
    (hit : covers g s) (miss : ∀ C ∈ allEdges s, ¬support g ⊆ C) :
    score (graft g l) s = score g s + edgeSum (load l) s :=
  CompleteMDC.graftScore g s l hit miss

theorem loads {A : Type} [DecidableEq A] (s : CompleteMDC.Tree A) (l : List (CompleteMDC.Tree A)) :
    edgeSum (load l) s = (l.map fun g => edgeSum (fun C => lineages C g) s).sum :=
  CompleteMDC.loads s l

theorem cherry {A : Type} [DecidableEq A] (s : CompleteMDC.Tree A) (u v : A) :
    edgeSum (fun C => lineages C (.fork (.leaf u) (.leaf v))) s + depth s {u,v} =
      depth s {u} + depth s {v} :=
  CompleteMDC.cherry s u v

theorem balance {A : Type} [DecidableEq A] (C : Finset A) (xs : List A) (es : List (A × A)) :
    load (bouquet es ++ singles xs) C +
        (es.map fun e => contains {e.1,e.2} C).sum =
      ((bouquet es ++ singles xs).map (copies C)).sum :=
  CompleteMDC.balance C xs es

theorem sumDepth {A : Type} [DecidableEq A] (s : CompleteMDC.Tree A) (es : List (A × A)) :
    edgeSum (fun C => (es.map fun e => contains {e.1,e.2} C).sum) s =
      (es.map fun e => depth s {e.1,e.2}).sum :=
  CompleteMDC.sumDepth s es

theorem combine {A : Type} [DecidableEq A] (s g : CompleteMDC.Tree A) (f e : Finset A → ℕ) (M : ℕ)
    (h : complete g s) (full : ∀ C ∈ allEdges s, f C + e C = M*copies C g) :
    edgeSum f s + edgeSum e s = M * levels s :=
  CompleteMDC.combine s g f e M h full

theorem multiCopy {A : Type} [DecidableEq A] (s g : CompleteMDC.Tree A) (xs : List A) (es : List (A × A)) (M : ℕ)
    (hit : covers g s) (miss : ∀ C ∈ allEdges s, ¬support g ⊆ C)
    (h : complete g s)
    (full : ∀ C ∈ allEdges s, ((bouquet es ++ singles xs).map (copies C)).sum = M*copies C g) :
    score (graft g (bouquet es ++ singles xs)) s + (es.map fun e => depth s {e.1,e.2}).sum =
      score g s + M*levels s :=
  CompleteMDC.multiCopy s g xs es M hit miss h full

theorem ceiling {A : Type} (s : CompleteMDC.Tree A) : levels s + size s ≤ size s * size s :=
  CompleteMDC.ceiling s

theorem residual {A : Type} [DecidableEq A] (g s : CompleteMDC.Tree A) (h : complete g s) : score g s < 2*size s^2 :=
  CompleteMDC.residual g s h

theorem budget (n m h Q M P L c b d K : ℕ)
    (q : Q = 2*n^2+1) (u : M = Q*m*n+Q)
    (res : b < Q) (identity : c + Q*L = b + M*P)
    (lo : n*h ≤ P) (hi : L ≤ m*n)
    (shape : P = n*h → L + d = m*h) (rangeK : K ≤ 2*(m*h)) :
    c + Q*(m*h) ≤ M*(n*h) + Q*(K/2) + 2*n^2 ↔ P = n*h ∧ 2*d ≤ K :=
  CompleteMDC.budget n m h Q M P L c b d K q u res identity lo hi shape rangeK

theorem graphScore {A : Type} [DecidableEq A] {E : Type} [Fintype E] (s : CompleteMDC.Tree A) (g : E → CompleteMDC.Tree A)
    (P : E → Finset A) (h : ℕ) (D : E → ℕ)
    (costs : ∀ e, score (g e) s + depth s (P e) + 2*(size s-1) = levels s)
    (arrange : ∀ e, depth s (P e) + D e = h+1) :
    (∑ e, (score (g e) s : ℝ)) =
      Fintype.card E * ((levels s : ℝ)-2*((size s:ℝ)-1)-(h+1)) +
      ((∑ e, D e : ℕ):ℝ) :=
  CompleteMDC.graphScore s g P h D costs arrange

theorem incidence {A : Type} (n : ℝ) (p : CompleteMDC.Tree A → ℕ) (v : CompleteMDC.Tree A → ℝ)
    (J : Type) [Fintype J] (hn : 1024 ≤ n) (t : CompleteMDC.Tree A)
    (cap : (size t : ℝ) ≤ 2*n) (h : frequencies n p v J t) :
    localData n p v t :=
  CompleteMDC.incidence n p v J hn t cap h

theorem allData {A : Type} (n : ℝ) (p : CompleteMDC.Tree A → ℕ) (v : CompleteMDC.Tree A → ℝ)
    (J : Type) [Fintype J] (hn : 1024 ≤ n) (s : CompleteMDC.Tree A)
    (cap : (size s : ℝ) ≤ 2*n) (h : onClades (frequencies n p v J) s) :
    validData n p v s :=
  CompleteMDC.allData n p v J hn s cap h

theorem oneCopy {A : Type} [DecidableEq A] {I E : Type} [Fintype I] [Nonempty I] [Fintype E]
    (g : I → CompleteMDC.Tree A) (s : CompleteMDC.Tree A) (p : CompleteMDC.Tree A → ℕ)
    (J : Type) [Fintype J] (n : ℝ) (h K : ℕ) (hn : 1024 ≤ n)
    (total : (size s : ℝ) = 2*n) (power : size s = 2^(h+1))
    (all : ∀ i, complete (g i) s) (freq : onClades (frequencies n p (average g) J) s)
    (num : n^6 ≤ Fintype.card I)
    (simple : (Fintype.card E:ℝ) ≤ n^2) (hh : (h:ℝ)+1 ≤ 2*n)
    (bound : K ≤ 2*h*Fintype.card E)
    (u v z : E → A) (xs : E → List A) (D : E → ℕ)
    (f : E → CompleteMDC.Tree A) (form : ∀ e, f e = graft
      (.fork (.fork (.leaf (u e)) (.leaf (v e))) (.leaf (z e))) (singles (xs e)))
    (allF : ∀ e, complete (f e) s)
    (spans : disciplined p s → ∀ e C, C ∈ allEdges s →
      ¬({u e,v e,z e} : Finset A) ⊆ C)
    (arrange : disciplined p s → ∀ e, depth s {u e,v e} + D e = h+1) :
    (∑ i, (score (g i) s : ℝ)) + (∑ e, (score (f e) s : ℝ)) ≤
      Fintype.card I * ideal n (2*n) +
      Fintype.card E * (2*n*(h+1)-2*(2*n-1)-(h+1)) + ((K/2 : ℕ):ℝ) ↔
      disciplined p s ∧ 2*(∑ e, D e) ≤ K :=
  CompleteMDC.oneCopy g s p J n h K hn total power all freq num simple hh bound u v z xs D f form allF spans arrange

theorem oneGene {A : Type} [DecidableEq A] (s g : CompleteMDC.Tree A) (xs : List A) (es : List (A × A))
    (m h Q M L d K : ℕ)
    (hit : covers g s) (miss : ∀ C ∈ allEdges s, ¬support g ⊆ C)
    (all : complete g s)
    (full : ∀ C ∈ allEdges s, ((bouquet es ++ singles xs).map (copies C)).sum = M*copies C g)
    (power : size s = 2^h)
    (q : Q = 2*(size s)^2+1) (u : M = Q*m*size s+Q)
    (repeats : (es.map fun e => depth s {e.1,e.2}).sum = Q*L)
    (hi : L ≤ m*size s)
    (shape : uniform s → L + d = m*h) (rangeK : K ≤ 2*(m*h)) :
    score (graft g (bouquet es ++ singles xs)) s + Q*(m*h) ≤
      M*(size s*h) + Q*(K/2) + 2*(size s)^2 ↔ uniform s ∧ 2*d ≤ K :=
  CompleteMDC.oneGene s g xs es m h Q M L d K hit miss all full power q u repeats hi shape rangeK

end CompleteMDCChallenge
