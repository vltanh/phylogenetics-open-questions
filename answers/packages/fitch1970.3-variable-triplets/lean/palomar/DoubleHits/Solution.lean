module
public import DoubleHits.Cases
public section

namespace DoubleHitsChallenge
open DoubleHits Finset
open scoped Classical
variable {I S K : Type}

theorem changed_law (k : H) : law (changed k) :=
  DoubleHits.changed_law k

theorem seen_law (k : H) : law (seen k) :=
  DoubleHits.seen_law k

theorem reduce_step [Fintype I] [Fintype S] [Fintype K] (w : S → ℝ) (active : S → I → Bool) (a q b : ℝ)
    (P : K → K → ℝ) (hw : law w) (hs : ∀ s, law (weights q active s))
    (ha : ∀ i, (∑ s, if active s i then w s else 0) = a) (hp : ∀ k, law (P k))
    (i : I) (f : Bool → K → ℝ) (x : Full S I K) :
    globalStep w active q b P (single active i f) x =
      single active i (step a q b P f) x :=
  DoubleHits.reduce_step w active a q b P hw hs ha hp i f x

theorem tag_total [Fintype I] [Fintype S] [Fintype K] (w : S → ℝ) (active : S → I → Bool) (a q b : ℝ)
    (P : K → K → ℝ) (hw : law w) (hs : ∀ s, law (weights q active s))
    (ha : ∀ i, (∑ s, if active s i then w s else 0) = a) (hp : ∀ k, law (P k))
    (g : K → ℝ) (n : ℕ) (k : K) :
    avg w (fun s => chain (globalStep w active q b P)
      (countValue g) n (s,fun _ => k)) =
      Fintype.card I * perSite a q b P g n k :=
  DoubleHits.tag_total w active a q b P hw hs ha hp g n k

theorem lag_probability (a q b : ℝ) (j : ℕ) :
    let move := fun f : Bool → ℝ => fun s => mix b (f s) (mix a (f true) (f false))
    let risk := fun s : Bool => if s then q else 0
    chain move risk j true = same (a*q) q b j :=
  DoubleHits.lag_probability a q b j

theorem short_values (N a q b : ℝ) (unit : N * (a*q) = 1) :
    expected N a q b 2 = 2/3 * same (a*q) q b 1 ∧
    expected N a q b 3 = 2/3 * (2 * same (a*q) q b 1 + same (a*q) q b 2) -
        14/9 * same (a*q) q b 1 ^ 2 ∧
    N * perSite a q b seen double 3 0 - expected N a q b 3 =
        2/9 * same (a*q) q b 1 ^ 2 :=
  DoubleHits.short_values N a q b unit

theorem recover (N a q b : ℝ) (unit : N * (a*q) = 1) (var : q ≠ a*q) (mem : b ≠ 0) :
    let u := 1/N
    let r := 3/2 * expected N a q b 2
    let t := 3/2 * expected N a q b 3 - 2*r + 7/3*r^2
    let beta := (t-u)/(r-u)
    let inv := u + (r-u)/beta
    beta = b ∧ inv = q ∧ u/inv = a ∧ lost (u/inv) beta = lost a b :=
  DoubleHits.recover N a q b unit var mem

theorem fresh [Fintype K] (a q : ℝ) (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    perSite a q 0 P g n = chain (fun f k => mix (a*q) (avg (P k) f) (f k)) g n :=
  DoubleHits.fresh a q P g n

theorem frozen [Fintype K] (a q : ℝ) (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) (k : K) :
    perSite a q 1 P g n k =
      mix a (chain (fun f z => mix q (avg (P z) f) (f z)) g n k) (g k) :=
  DoubleHits.frozen a q P g n k

theorem loss_probability (a b : ℝ) : mix b 0 (mix a 0 1) = lost a b :=
  DoubleHits.loss_probability a b

theorem condition_short (u q b : ℝ) (x y : ℝ)
    (t : x * (1 - same u q b 1 / 3) = 2/3 * same u q b 1)
    (v : y * (1 - (2 * same u q b 1 + same u q b 2)/3 + 2/9 * same u q b 1 ^ 2) =
      2/3 * (2 * same u q b 1 + same u q b 2 - 3 * same u q b 1 ^ 2))
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let r := 3*x/(2+x)
    let s := (y*(9+2*r^2)+18*r^2)/(6+3*y)-2*r
    r = same u q b 1 ∧ s = same u q b 2 :=
  DoubleHits.condition_short u q b x y t v hx hy

theorem forward [Fintype K] (P : K → K → ℝ) (v : K → ℝ) (d : ℕ → ℝ) (limit : ℕ)
    (e : K → ℝ) :
    reportMean (fun f k => avg (P k) f) v d limit e =
    ∑ n ∈ range (limit+1), d n *
      avg (chain (fun u j => avg u (fun i => P i j)) v n) e :=
  DoubleHits.forward P v d limit e

theorem pmf_exists [Fintype K] (P : K → K → ℝ) (v : K → ℝ) (d : ℕ → ℝ) (L : ℕ) :
    ∃ pmf : K → ℝ, ∀ f, reportMean (fun g k => avg (P k) g) v d L f = avg pmf f :=
  DoubleHits.pmf_exists P v d L

theorem bin_mean [Fintype K] (T : (K → ℝ) → K → ℝ) (v : K → ℝ) (d : ℕ → ℝ)
    (limit : ℕ) (likelihood count : K → ℝ)
    (prob : 0 < reportMean T v d limit likelihood)
    (pmf : K → ℝ)
    (mass : ∀ f, reportMean T v d limit f = avg pmf f) :
    reportMean T v d limit (fun x => likelihood x * count x) /
      reportMean T v d limit likelihood =
    avg (fun x => pmf x * likelihood x / avg pmf likelihood) count ∧
    (∑ x, pmf x * likelihood x / avg pmf likelihood) = 1 :=
  DoubleHits.bin_mean T v d limit likelihood count prob pmf mass

theorem lump [Fintype K] {J : Type} [Fintype J] (P : K → K → ℝ) (Q : J → J → ℝ)
    (state : K → J)
    (block : ∀ x j, (∑ y, if state y = j then P x y else 0) = Q (state x) j)
    (n : ℕ) (f : J → ℝ) (x : K) :
    chain (fun g k => avg (P k) g) (fun k => f (state k)) n x =
      chain (fun g j => avg (Q j) g) f n (state x) :=
  DoubleHits.lump P Q state block n f x

theorem range_bound (k : ℕ) (f : ℕ → ℝ) (lo hi : ℕ) (sizes : Fin k → ℕ)
    (bounds : ∀ i, f lo ≤ f (sizes i) ∧ f (sizes i) ≤ f hi) :
    k * f lo ≤ ∑ i, f (sizes i) ∧ (∑ i, f (sizes i)) ≤ k * f hi ∧
    (∑ _i : Fin k, f lo) = k * f lo ∧ (∑ _i : Fin k, f hi) = k * f hi :=
  DoubleHits.range_bound k f lo hi sizes bounds

theorem segment_zero [Fintype K] (p : K → ℝ) (D : K → ℕ) (t : ℕ) :
    (∑ x : Fin 0 → K, if (∑ i, D (x i)) = t then ∏ i, p (x i) else 0) =
      if 0 = t then 1 else 0 :=
  DoubleHits.segment_zero p D t

theorem segment_succ [Fintype K] (p : K → ℝ) (D : K → ℕ) (n t : ℕ) :
    (∑ x : Fin (n+1) → K, if (∑ i, D (x i)) = t then ∏ i, p (x i) else 0) =
      ∑ k, if D k ≤ t then p k *
        ∑ y : Fin n → K, if (∑ i, D (y i)) = t-D k then ∏ i, p (y i) else 0
        else 0 :=
  DoubleHits.segment_succ p D n t

theorem segment_mean [Fintype K] (p : K → ℝ) (hp : ∑ k, p k = 1) (D : K → ℝ) (n : ℕ) :
    (∑ x : Fin n → K, (∏ i, p (x i)) * ∑ i, D (x i)) = n * avg p D :=
  DoubleHits.segment_mean p hp D n

theorem average_loss (c self other : ℝ) (hc : c ≠ 0) :
    (self + (c-1)*other)/c = mix (1/c) self other ∧
    (other + (c-1)*other)/c = other ∧
    (0 + (c-1)*other)/c = (1-1/c)*other :=
  DoubleHits.average_loss c self other hc

theorem feasible (c mean other : ℝ) (hc : 1 < c) :
    (∃ self : ℝ, 0 ≤ self ∧ self ≤ 1 ∧ 0 ≤ other ∧ other ≤ 1 ∧
      (self + (c-1)*other)/c = mean) ↔
    max 0 ((c*mean-1)/(c-1)) ≤ other ∧ other ≤ min 1 (c*mean/(c-1)) :=
  DoubleHits.feasible c mean other hc

theorem persistence (s : ℕ → ℝ) (init : s 0 = 1)
    (l h : ℝ) (hi : h ≤ 1) (lh : l ≤ h)
    (bound : ∀ n, (1-h)*s n ≤ s (n+1) ∧ s (n+1) ≤ (1-l)*s n) (r : ℕ) :
    (1-h)^r ≤ s r ∧ s r ≤ (1-l)^r :=
  DoubleHits.persistence s init l h hi lh bound r

theorem static_ratio [Fintype I] (r : I → ℝ) (hr : law r) (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (n : ℝ) (hn : n ≠ 0) :
    ((∑ i, (x*r i)*(y*r i))/n) / (((∑ i, x*r i)/n)*((∑ i, y*r i)/n)) =
      n * ∑ i, r i^2 :=
  DoubleHits.static_ratio r hr x y hx hy n hn

theorem static_support [Fintype I] (r : I → ℝ) (hr : law r) (n c : ℝ)
    (uniform : ∀ i, r i = 0 ∨ r i = 1/c) :
    (n * ∑ i, r i^2) = n/c :=
  DoubleHits.static_support r hr n c uniform

theorem projected [Fintype K] (a q h l b : ℝ) (balance : mix q h l = b + (1-b)*a)
    (P : K → K → ℝ) (f : Bool → K → ℝ) (z : ℝ) (k : K) :
    start z (response q h l ((1-b)*a) P f) k =
      mix b (start z f k) (start a f k) +
        z*q * (avg (P k) (start h f) - start h f k) :=
  DoubleHits.projected a q h l b balance P f z k

theorem suffices_rates [Fintype K] (a q h l b : ℝ) (balance : mix q h l = b + (1-b)*a)
    (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    (start a (value q h l ((1-b)*a) P g n),start h (value q h l ((1-b)*a) P g n)) =
      reduced (a*q) (h*q) b P g n :=
  DoubleHits.suffices_rates a q h l b balance P g n

theorem equal_retention [Fintype K] (a q b : ℝ) (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    perSite a q b P g n = (reduced (a*q) ((b+(1-b)*a)*q) b P g n).1 :=
  DoubleHits.equal_retention a q b P g n

theorem ambiguity [Fintype K] (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    possible 12 4 (2/3) (2/3) ∧ possible 12 2 (1/3) (5/6) ∧
    perSite (4/12) (1/4) (1/2) P g n =
      start (2/12) (value (1/2) (1/3) (5/6) (1/12) P g n) :=
  DoubleHits.ambiguity P g n

theorem pattern (r s all3 pair apart : ℝ) (three : all3 = r^2)
    (pairs : pair + 3*all3 = 2*r+s) (total : pair + all3 + apart = 1) :
    (1-r) + r*(2/3) = 1-r/3 ∧
    apart + 2/3*pair + 2/9*all3 = 1-(2*r+s)/3+2/9*r^2 ∧
    2/3*pair = 2/3*(2*r+s-3*r^2) ∧
    2/3*pair + 4/9*all3 = 2/3*(2*r+s) - 14/9*r^2 :=
  DoubleHits.pattern r s all3 pair apart three pairs total

theorem gap_inverse (u q b r s : ℝ) (var : q ≠ u) (mem : b ≠ 0)
    (one : r = same u q b 1) (two : s = same u q b 2) :
    let beta := (s-u)/(r-u)
    beta = b ∧ u+(r-u)/beta = q :=
  DoubleHits.gap_inverse u q b r s var mem one two

theorem matrix [Fintype I] [Fintype S] [Fintype K] (w : S → ℝ) (active : S → I → Bool) (q b : ℝ) (P : K → K → ℝ) :
    ∃ A : Full S I K → Full S I K → ℝ,
      globalStep w active q b P = fun f x => avg (A x) f :=
  DoubleHits.matrix w active q b P

end DoubleHitsChallenge
