module
public import DependentScores.Trees
public section

namespace DependentScoresChallenge
open DependentScores Finset Filter Topology
open scoped Classical
variable {n : ℕ} {X : Type} [Fintype X]
variable {K : X → X → ℝ} {p g h : X → ℝ}
variable {Y I : Type} [Fintype Y] [Fintype I]
variable {A : Type} [DecidableEq A]

theorem corrector (K : X → X → ℝ) (p g : X → ℝ)
    (rows : ∀ i, law (K i)) (prob : law p) (stat : stationary K p) (irr : joined K) :
    ∃ h : X → ℝ, poisson K p g h :=
  DependentScores.corrector K p g rows prob stat irr

theorem cumulative (po : poisson K p g h) (n : ℕ) (x : X) (t : Point X) (y : X) :
    total p g h 0 (initial x) = 0 ∧
    total p g h (n+1) (move K h t y) = total p g h n t + g t.last :=
  DependentScores.cumulative po n x t y

theorem run_last (m : Model K p) (h : X → ℝ) (n : ℕ) (f : X → ℝ) :
    run K p h n (fun t => f t.last) = avg p f :=
  DependentScores.run_last m h n f

theorem total_mean (m : Model K p) (g h : X → ℝ) (n : ℕ) :
    run K p h n (total p g h n) = n * avg p g :=
  DependentScores.total_mean m g h n

theorem second (m : Model K p) (h : X → ℝ) (n : ℕ) :
    run K p h n (fun t => t.value^2) = n * avg p (variance K h) :=
  DependentScores.second m h n

theorem fourth (m : Model K p) (h : X → ℝ) (B : ℝ)
    (inc : ∀ i j, |grad K h i j| ≤ B) (n : ℕ) :
    run K p h n (fun t => t.value^4) ≤ 4*B^4*(n:ℝ)^2 :=
  DependentScores.fourth m h B inc n

theorem strict_bound (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (n : ℕ)
    (large : B < n * avg p g) :
    run K p h n (event fun t => total p g h n t ≤ 0) ≤
      4*B^4*(n:ℝ)^2 / (n * avg p g - B)^4 :=
  DependentScores.strict_bound m g h B span n large

theorem quadratic_tail (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (n : ℕ)
    (pos : 0 < n * avg p g) (large : 2*B ≤ n * avg p g) :
    run K p h n (event fun t => total p g h n t ≤ 0) ≤
      (64 * B^4 / (avg p g)^4) / (n:ℝ)^2 :=
  DependentScores.quadratic_tail m g h B span n pos large

theorem boundary_lower (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0) (n : ℕ)
    (long : 4*B^2 ≤ n * avg p (variance K h)) :
    n * avg p (variance K h) / 4 ≤ run K p h n (fun t => total p g h n t ^ 2) :=
  DependentScores.boundary_lower m g h B span tie n long

theorem boundary_upper (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0) (n : ℕ) (hn : 0 < n) :
    run K p h n (fun t => total p g h n t ^ 4) ≤ 40*B^4*(n:ℝ)^2 :=
  DependentScores.boundary_upper m g h B span tie n hn

theorem boundary_prob (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0) (n : ℕ) (hn : 0 < n)
    (long : 4*B^2 ≤ n * avg p (variance K h)) (b : 0 < B)
    (v : 0 < avg p (variance K h)) :
    (avg p (variance K h))^2 / (5120*B^4) ≤
      run K p h n (event fun t => total p g h n t < 0) :=
  DependentScores.boundary_prob m g h B span tie n hn long b v

theorem no_variance (m : Model K p) (g h : X → ℝ) (B : ℝ)
    (span : ∀ i j, |h i - h j| ≤ B) (tie : avg p g = 0)
    (flat : avg p (variance K h) = 0) (n : ℕ) :
    1 ≤ (B+2) * run K p h n (event fun t => total p g h n t < 1) :=
  DependentScores.no_variance m g h B span tie flat n

theorem strict_success (m : Model K p) (g h : X → ℝ) (pos : 0 < avg p g) :
    Summable (fun n => run K p h n (event fun t => total p g h n t < 1)) :=
  DependentScores.strict_success m g h pos

theorem strict_loss (m : Model K p) (g h : X → ℝ) (neg : avg p g < 0) :
    Summable (fun n => run K p h n (event fun t => 0 ≤ total p g h n t)) :=
  DependentScores.strict_loss m g h neg

theorem criterion (m : Model K p) (g h : X → ℝ) :
    Tendsto (fun n => run K p h n (event fun t => total p g h n t < 1)) atTop (𝓝 0) ↔
      0 < avg p g :=
  DependentScores.criterion m g h

theorem consistency (m : Model K p) (irr : joined K) (g : X → ℝ) :
    ∃ h, poisson K p g h ∧
      (Tendsto (fun n => run K p h n (event fun t => total p g h n t < 1)) atTop (𝓝 0) ↔
        0 < avg p g) :=
  DependentScores.consistency m irr g

theorem bridge (po : poisson K p g h) (n : ℕ) (f : ℝ → X → ℝ) :
    path K p g n f = run K p h n (fun t => f (total p g h n t) t.last) :=
  DependentScores.bridge po n f

theorem one_rival (m : Model K p) (sol : ∀ g, ∃ h, poisson K p g h) (g : X → ℝ) :
    Tendsto (oneRisk K p g) atTop (𝓝 0) ↔ 0 < avg p g :=
  DependentScores.one_rival m sol g

theorem sandwich (m : Model K p) (G : X → I → ℝ) (n : ℕ) :
    (∀ i, oneRisk K p (fun x => G x i) n ≤ risk K p G n) ∧
    risk K p G n ≤ ∑ i, oneRisk K p (fun x => G x i) n :=
  DependentScores.sandwich m G n

theorem score_criterion (m : Model K p) (sol : ∀ g, ∃ h, poisson K p g h) (G : X → I → ℝ) :
    Tendsto (risk K p G) atTop (𝓝 0) ↔ ∀ i, 0 < avg p (fun x => G x i) :=
  DependentScores.score_criterion m sol G

theorem summable_risk (m : Model K p) (sol : ∀ g, ∃ h, poisson K p g h) (G : X → I → ℝ)
    (gaps : ∀ i, 0 < avg p (fun x => G x i)) : Summable (risk K p G) :=
  DependentScores.summable_risk m sol G gaps

theorem mixture (p : X → ℝ) (e : X → Y → ℝ) (f : X × Y → ℝ) :
    avg (mixed p e) f = avg p (fun i => avg (e i) (fun a => f (i,a))) :=
  DependentScores.mixture p e f

theorem hidden_model (m : Model K p) (e : X → Y → ℝ) (he : ∀ x, law (e x)) :
    Model (hiddenKernel K e) (mixed p e) :=
  DependentScores.hidden_model m e he

theorem lift_poisson (m : Model K p) (irr : joined K) (e : X → Y → ℝ) (he : ∀ x, law (e x))
    (f : X × Y → ℝ) :
    ∃ u, poisson (hiddenKernel K e) (mixed p e) f u :=
  DependentScores.lift_poisson m irr e he f

theorem hidden_consistency (m : Model K p) (irr : joined K) (e : X → Y → ℝ)
    (he : ∀ x, law (e x)) (G : X × Y → I → ℝ) :
    let r := risk (hiddenKernel K e) (mixed p e) G
    (Tendsto r atTop (𝓝 0) ↔ ∀ i, 0 < avg p (fun x => avg (e x) (fun a => G (x,a) i))) ∧
    (Tendsto r atTop (𝓝 0) → Summable r) :=
  DependentScores.hidden_consistency m irr e he G

theorem quartet_min (a b c d : A) :
    IsLeast {k | ∃ x y, cost a b c d x y = k}
      (distinctCount a b c d - 1 + extra a b c d) :=
  DependentScores.quartet_min a b c d

theorem quartet_scores (a b c d : A) (k : ℕ) (opt : IsLeast {n | ∃ x y, cost a b c d x y = n} k) :
    k + vote a b c d = distinctCount a b c d - 1 + informative a b c d ∧
    (if k = distinctCount a b c d - 1 then 0 else 1) + vote a b c d = informative a b c d :=
  DependentScores.quartet_scores a b c d k opt

theorem pair_law (a b : ℝ) (i j : Fin n) :
    pair a b i j = reset (a*b) i j :=
  DependentScores.pair_law a b i j

theorem support_gap (a b c d e : ℝ) (i : Fin n) :
    agree a b c d e i - cross a b c d e i = gap n a b c d e :=
  DependentScores.support_gap a b c d e i

theorem rival_gap (a b c d e : ℝ) (i : Fin n) :
    cross a b c d e i - cross a b d c e i =
      ((n:ℝ)-1)/n^2*e*(a-b)*(c-d) :=
  DependentScores.rival_gap a b c d e i

theorem triple_scores (a b c : Bool) :
    triple a b c + rootVote a b c =
      (if a ∨ b ∨ c then 1 else 0) + (rootVote a b c + rootVote a c b + rootVote b c a) ∧
    incompatible (triple a b c) + rootVote a b c =
      rootVote a b c + rootVote a c b + rootVote b c a :=
  DependentScores.triple_scores a b c

theorem triple_law (r q a b c : ℝ) :
    rootMass r q a b c true true false = (1-r)*(q+(1-q)*a*b)*(1-c) ∧
    rootMass r q a b c true false true = (1-r)*(1-q)*a*(1-b)*c ∧
    rootMass r q a b c false true true = (1-r)*(1-q)*(1-a)*b*c :=
  DependentScores.triple_law r q a b c

theorem multistate (k a b c d q : ℝ) (hk : 2 ≤ k) :
    contrast k a b c d q =
    q * (1-a-b-c-d+k/(k-1)*(a*c+b*d) + k*(k-2)/(k-1)^2*(a*b+a*d+b*c+c*d)
      - k^2*(k-2)/(k-1)^3*(a*b*c+a*b*d+a*c*d+b*c*d)
      + k^3*(k-2)/(k-1)^4*a*b*c*d) - (a-d)*(c-b)/(k-1) ∧
    (k-1)/k^2*fidelity k q*(fidelity k a-fidelity k b)*(fidelity k c-fidelity k d) =
      other k a b c d q :=
  DependentScores.multistate k a b c d q hk

theorem reversal :
    switchSign rootFirst rootSecond ∧
    switchSign (fun p => contrast 2 p 0.08 p 0.08 0.08) (fun p => other 2 p 0.08 p 0.08 0.08) ∧
    switchSign (fun p => contrast 4 p 0.04 p 0.04 0.04) (fun p => other 4 p 0.04 p 0.04 0.04) :=
  DependentScores.reversal

theorem one_change (k : ℕ) (hit costGap : ℝ)
    (lo : 0 ≤ hit) (le : hit ≤ k) (zero : k = 0 → 0 ≤ costGap)
    (one : k = 1 → hit ≤ costGap) (many : 2 ≤ k → 1 - (k:ℝ) ≤ costGap) :
    hit - ((k:ℝ)*(k-1:ℝ)/2 + hit*(k-1:ℝ)) ≤ costGap :=
  DependentScores.one_change k hit costGap lo le zero one many

theorem penalty (k t r : ℕ) (fits : t ≤ k) (constant : r = 0 → t = 0)
    (many : 2 ≤ k) (freeT freeR : Prop) :
    1 - (k:ℝ) ≤ (r:ℝ) - t ∧
    1 - (k:ℝ) ≤ (if freeR then (0:ℝ) else 1) - (if freeT then 0 else 1) :=
  DependentScores.penalty k t r fits constant many freeT freeR

theorem history_gap {J : Type} [Fintype J] (p : X → ℝ) (hp : law p)
    (k : X → J → ℕ) (hit d : X → J → ℝ)
    (lo : ∀ x i, 0 ≤ hit x i) (le : ∀ x i, hit x i ≤ k x i)
    (zero : ∀ x i, k x i = 0 → 0 ≤ d x i) (one : ∀ x i, k x i = 1 → hit x i ≤ d x i)
    (many : ∀ x i, 2 ≤ k x i → 1 - (k x i:ℝ) ≤ d x i)
    (signal : avg p (fun x => ∑ i, ((k x i:ℝ)*(k x i-1:ℝ)/2 + hit x i*(k x i-1:ℝ))) <
      avg p (fun x => ∑ i, hit x i)) :
    0 < avg p (fun x => ∑ i, d x i) :=
  DependentScores.history_gap p hp k hit d lo le zero one many signal

theorem independent_bound {E : Type} [Fintype E] (p : X → ℝ)
    (F : X → E → ℝ) (q : E → ℝ) (s : ℝ)
    (mean : ∀ i, avg p (fun x => F x i) = q i)
    (second : ∀ i j, avg p (fun x => F x i * F x j) = if i = j then q i else q i * q j)
    (mass : ∑ i, q i = s) (e : E) :
    let k := fun x => ∑ i, F x i
    avg p (fun x => k x * (k x - 1) / 2 + F x e * (k x - 1)) =
      (s^2 - ∑ i, q i ^ 2)/2 + q e*(s-q e) :=
  DependentScores.independent_bound p F q s mean second mass e

theorem small_tree {E : Type} [Fintype E] (q : E → ℝ) (s : ℝ) (e : E)
    (small : s < 1) (weight : s^2 / (2*(1-s)) < q e) :
    (s^2 - ∑ i, q i ^ 2)/2 + q e*(s-q e) < q e :=
  DependentScores.small_tree q s e small weight

end DependentScoresChallenge
