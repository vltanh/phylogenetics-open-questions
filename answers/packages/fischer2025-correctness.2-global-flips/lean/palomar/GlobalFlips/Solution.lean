module
public import GlobalFlips.Local
public section

namespace GlobalFlipsChallenge
open GlobalFlips Finset
open scoped Classical
theorem vertex (a b c : Msg) :
    conflict b c + conflict a (joinMsg b c) =
      classC 0 a b c + classC 1 a b c + classD a b c ∧
    incident 0 1 a b c = classC 1 a b c + classD a b c ∧
    incident 1 0 a b c = classC 0 a b c + classD a b c ∧
    ∀ p : Fin 2, let q : Msg := p.castSucc
                 incident q 2 a b c = 2*classC q a b c + classE q a b c ∧
                 incident 2 q a b c = classB q a b c + 2*classE q a b c ∧
                 (0 < incident q q a b c → freq q a b c = 3 ∨ classB q a b c = 1) :=
  GlobalFlips.vertex a b c

theorem associative (z : ℤ) (a b c : ℤ × ℤ) :
    combine z (combine z a b) c = combine z a (combine z b c) ∧
    combine z a b = combine z b a :=
  GlobalFlips.associative z a b c

theorem shift {n : ℕ} (p : Fin n → Bool) (i : Fin n) :
    weight (swapAt p i) - weight p = if p i then -1 else 1 :=
  GlobalFlips.shift p i

theorem separate {n : ℕ} (p : Fin n → Bool) (i j : Fin n) (ne : i ≠ j)
    (hl : large (swapAt p i)) (hc : compatible (swapAt p i) (swapAt p j)) :
    weight (swapAt p i) + 2 = weight (swapAt p j) ∨
    weight (swapAt p j) + 2 = weight (swapAt p i) :=
  GlobalFlips.separate p i j ne hl hc

theorem fromSplits {X : Type*} [Fintype X] {n : ℕ}
    (F : Fin n → Equiv.Perm X) (f : X → Fin n → Bool) (t s : X → ℤ)
    (inv : ∀ i x, F i (F i x) = x) (flip : ∀ i x, f (F i x) = swapAt (f x) i)
    (T : TreeData F (weight ∘ f) t) (S : TreeData F (weight ∘ f) s)
    (base : ∀ x, t x = 0 → s x = 0) (diff : ∃ x, active t s x)
    (equal : ∀ j, shortfall t j = shortfall s j)
    (big : ∀ x, active t s x → large (f x))
    (comp : ∀ x y, t x = 1 → t y = 1 → compatible (f x) (f y)) :
    Input F (weight ∘ f) t s :=
  GlobalFlips.fromSplits F f t s inv flip T S base diff equal big comp

variable {X : Type*} {n : ℕ} {F : Fin n → Equiv.Perm X} {w t s : X → ℤ}

theorem lowerSlope (T : Profile F t) (S : Profile F s) (j : ℤ) (x : X)
    (hx : t x = j ∧ j < s x) (b : ℤ) (hb : b ≤ ∑ i, change F t x i) :
    (n:ℤ) - 4 * s x + b * (s x - j - 1) ≤ ∑ i, upstream t s j x (F i x) :=
  GlobalFlips.lowerSlope T S j x hx b hb

theorem lower (T : Profile F t) (S : Profile F s) (j : ℤ) (x : X) :
    (n - 4 * j - 4 : ℤ) * gain t s j x ≤ ∑ i, upstream t s j x (F i x) :=
  GlobalFlips.lower T S j x

theorem localFlow (T : Profile F t) (S : Profile F s) (j : ℤ) (x : X) (i : Fin n) :
    upstream t s j x (F i x) ≤
      (if t x - t (F i x) = -1 then gain t s (j+1) (F i x) else 0) +
      reversal t s j (F i x) x +
      (if t x = t (F i x) then gain t s j (F i x) - gain t s j x else 0) :=
  GlobalFlips.localFlow T S j x i

theorem reverseCost (S : Profile F s) (j : ℤ) (hj : 1 ≤ j) (x : X) :
    3 * ∑ i, reversal t s j x (F i x) ≤ 2 * (j+2) * gain t s (j-1) x :=
  GlobalFlips.reverseCost (t := t) S j hj x

theorem byColour {a k u d : ℤ} (h : Counts n a k u d) :
    (h.red.flat : ℤ) + 2*h.red.down + h.red.b + h.red.e = 2*k ∧
    (h.blue.flat : ℤ) + 2*h.blue.down + h.blue.b + h.blue.e = 2*k ∧
    d ≤ 2*k ∧ (n:ℤ) - 4*k ≤ u - d ∧
    (4*k < n → (n:ℤ) - 4*k + 1 ≤ u - d) ∧
    (9 ≤ n → k = 2 → u ≤ 2 → n = 9 ∧ (a = 4 ∨ a = 5)) :=
  GlobalFlips.byColour h

theorem driftIdentity (H : TreeData F w t) (x : X) :
    ∑ i, change F t x i = rises F t x - falls F t x :=
  GlobalFlips.driftIdentity H x

theorem profile (H : TreeData F w t) : Profile F t :=
  GlobalFlips.profile H

variable [Fintype X]

theorem pairData (H : Input F w t s) : Pair F t s :=
  GlobalFlips.pairData H

theorem transport (I : ∀ i x, F i (F i x) = x) (U D C : X → X → ℤ)
    (bound : ∀ x i, U x (F i x) ≤ D (F i x) x + (C (F i x) x - C x (F i x))) :
    ∑ x, ∑ i, U x (F i x) ≤ ∑ x, ∑ i, D x (F i x) :=
  GlobalFlips.transport I U D C bound

theorem recurrence (H : Pair F t s) (j : ℤ) (hj : 1 ≤ j) :
    3 * ((n : ℤ) - 4 * j - 4) * mass t s j ≤
      6 * (j+1) * mass t s (j+1) + 2 * (j+2) * mass t s (j-1) :=
  GlobalFlips.recurrence H j hj

theorem difference (H : Pair F t s) (k : ℕ) :
    mass t s k - ∑ j ∈ range k, mass t s j ≤ gap t s k :=
  GlobalFlips.difference H k

theorem initial (H : Pair F t s) : mass t s 0 = 0 ∧ 0 < mass t s 1 :=
  GlobalFlips.initial H

theorem growth (H : Pair F t s) (k : ℕ) (hk : 1 ≤ k)
    (hn : 25*k + 1 ≤ 3*n) :
    2 * mass t s (k-1 : ℤ) ≤ mass t s k ∧
    (∑ i ∈ range k, mass t s i) < mass t s k :=
  GlobalFlips.growth H k hk hn

theorem globalBound (H : Pair F t s) (k : ℕ) (hk : 1 ≤ k)
    (hn : 25*k + 1 ≤ 3*n) : 0 < gap t s k :=
  GlobalFlips.globalBound H k hk hn

theorem outflow (H : Input F w t s) (hn : 9 ≤ n) (x : X) :
    2 * mark t s x ≤ ∑ i, charge t s x (F i x) ∧
    (active t s x → (∑ i, charge t s x (F i x)) ≤ 2 → balanced n w x) :=
  GlobalFlips.outflow H hn x

theorem edgeBound (H : Input F w t s) (x : X) (i : Fin n) :
    charge t s x (F i x) ≤ mark t s x * gain t s 2 (F i x) +
      (if t x = t (F i x) then residual t s (F i x) - residual t s x else 0) :=
  GlobalFlips.edgeBound H x i

theorem incoming (H : Input F w t s) (x : X) (h : t x = 2) :
    (∑ i, mark t s (F i x)) ≤ 2 ∧
    ((∀ y, active t s y → balanced n w y) → (∑ i, mark t s (F i x)) ≤ 1) :=
  GlobalFlips.incoming H x h

theorem cost (H : Input F w t s) (r : ℤ)
    (cap : ∀ x, t x = 2 → (∑ i, mark t s (F i x)) ≤ r) :
    ∑ x, ∑ i, charge t s x (F i x) ≤ r * mass t s 2 :=
  GlobalFlips.cost H r cap

theorem positiveTwo (H : Input F w t s) (hn : 9 ≤ n) :
    ∑ x, mark t s x < mass t s 2 :=
  GlobalFlips.positiveTwo H hn

theorem scoreTwo (H : Input F w t s) (hn : 9 ≤ n) : 0 < gap t s 2 :=
  GlobalFlips.scoreTwo H hn

theorem scoreOne (H : Pair F t s) : 0 < gap t s 1 :=
  GlobalFlips.scoreOne H

theorem scoreThree (H : Pair F t s) (hn : 21 ≤ n) : 0 < gap t s 3 :=
  GlobalFlips.scoreThree H hn

theorem twenty (H : Pair F t s) (k : ℕ) (hk : 1 ≤ k) (hn : 20*k ≤ n) :
    0 < gap t s k :=
  GlobalFlips.twenty H k hk hn

theorem fischer (H : Input F w t s) (k : ℕ) (hk : 1 ≤ k)
    (b : 9*k < n + 11)
    (sq : 9*(k:ℤ)^2 - 22*k + 17 < ((n:ℤ) - 9*k + 11)^2) :
    0 < gap t s k :=
  GlobalFlips.fischer H k hk b sq

end GlobalFlipsChallenge
