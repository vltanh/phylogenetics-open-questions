module
public import FairLCS.Short
public section

namespace FairLCSChallenge
open FairLCS Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem parseval (f : Cube ι → ℝ) :
    av (fun x => f x ^ 2) = ∑ s, coef f s ^ 2 :=
  FairLCS.parseval f

theorem flip_energy (f : Cube ι → ℝ) (i : ι) :
    av (fun x => (grad f i x)^2) =
      ∑ s : Finset ι, if i ∈ s then 4 * coef f s ^ 2 else 0 :=
  FairLCS.flip_energy f i

theorem noOdd (f : Cube ι → ℝ) (even : ∀ x, f (neg x) = f x)
    (s : Finset ι) (odd : Odd s.card) : coef f s = 0 :=
  FairLCS.noOdd f even s odd

theorem pairCoef (f : Cube ι → ℝ) {i k : ι} (h : i ≠ k) :
    row f i k = 2 * coef f {i,k} :=
  FairLCS.pairCoef f h

theorem levelTwo (f : Cube ι → ℝ) (i : ι) :
    energy (row f i) = ∑ s : Finset ι,
      if i ∈ s then (if s.card = 2 then 4 * coef f s ^ 2 else 0) else 0 :=
  FairLCS.levelTwo f i

theorem spectral (f : Cube ι → ℝ) (even : ∀ x, f (neg x) = f x) :
    16 * variance f + (∑ i, flat f i) + (∑ i, gap f i) ≤ 2 * Fintype.card ι :=
  FairLCS.spectral f even

theorem second (a : ι → ℝ) : av (fun x => LinearSum a x ^ 2) = energy a :=
  FairLCS.second a

theorem fourth (a : ι → ℝ) : av (fun x => LinearSum a x ^ 4) =
    3 * energy a ^ 2 - 2 * ∑ i, a i ^ 4 :=
  FairLCS.fourth a

theorem sixth (a : ι → ℝ) : av (fun x => LinearSum a x ^ 6) =
    15 * energy a ^ 3 - 30 * energy a * (∑ i, a i ^ 4) + 16 * ∑ i, a i ^ 6 :=
  FairLCS.sixth a

theorem correlation (f : Cube ι → ℝ) (i : ι) :
    av (fun x => grad f i x * LinearSum (row f i) x) = energy (row f i) :=
  FairLCS.correlation f i

theorem gap_pos {f : Cube ι → ℝ} (reg : Regular f) (i : ι) : 0 ≤ gap f i :=
  FairLCS.gap_pos reg i

theorem polynomial (s g : ℝ) (bound : |g| ≤ 1) :
    10 + 12 * s ^ 4 - 21 * s ^ 2 - s ^ 6 ≤ 54 * (1 + s^2 - 2 * (g * s)) :=
  FairLCS.polynomial s g bound

theorem momentBound {f : Cube ι → ℝ} (reg : Regular f) (i : ι) :
    10 + 36 * energy (row f i) ^ 2 - 21 * energy (row f i) - 15 * energy (row f i) ^ 3 +
      (30 * energy (row f i) - 24) * (∑ k, (row f i k)^4) -
      16 * (∑ k, (row f i k)^6) ≤ 54 * gap f i :=
  FairLCS.momentBound reg i

theorem numeric (u q r D : ℝ) (gu : 0 ≤ u) (gd : 0 ≤ D) (gq : 0 ≤ q)
    (qb : 4 * q ≤ 1 + 3 * D) (rb : 4 * r ≤ (1 + 3 * D) * q)
    (h : 10 + 36 * (1-u)^2 - 21 * (1-u) - 15 * (1-u)^3 +
      (30 * (1-u) - 24) * q - 16 * r ≤ 54 * u) :
    3 ≤ 20 * u + 4 * D :=
  FairLCS.numeric u q r D gu gd gq qb rb h

theorem localCost {f : Cube ι → ℝ} (reg : Regular f) (i : ι) (D : ℝ)
    (gd : 0 ≤ D) (bound : ∀ k, 2 * |row f i k| ≤ 1 + D) :
    3 ≤ 20 * gap f i + 4 * D :=
  FairLCS.localCost reg i D gd bound

theorem close {f : Cube ι → ℝ} {i j k : ι} (adj : Local f i j)
    (hi : k ≠ i) (hj : k ≠ j) :
    |row f i k - row f j k| ≤ flat f i + flat f j :=
  FairLCS.close adj hi hj

theorem opposite {f : Cube ι → ℝ} (reg : Regular f) {i j : ι} (ne : i ≠ j) (k : ι) :
    |row f i k + row f j k| ≤ 1 :=
  FairLCS.opposite reg ne k

theorem neighbor {f : Cube ι → ℝ} (reg : Regular f) {i j k : ι}
    (adj : Local f i j) (hi : k ≠ i) (hj : k ≠ j) :
    2 * |row f i k| ≤ 1 + (flat f i + flat f j) :=
  FairLCS.neighbor reg adj hi hj

theorem attain (x : Cube (Pos n)) : ∃ s, Valid x s ∧ lcs x = s.card :=
  FairLCS.attain x

theorem negative (n : ℕ) (x : Cube (Pos n)) : score n (neg x) = score n x :=
  FairLCS.negative n x

theorem single (n : ℕ) (x : Cube (Pos n)) (p : Pos n) :
    lcs x ≤ lcs (turn p x) + 1 :=
  FairLCS.single n x p

theorem swapCost (n : ℕ) {x : Cube (Pos n)} (b : Bool) (u v : Fin n)
    (adj : u.val+1 = v.val ∨ v.val+1 = u.val) (same : x (b,u) = x (b,v)) :
    lcs (turn (b,u) x) ≤ lcs (turn (b,v) x) + 1 :=
  FairLCS.swapCost n b u v adj same

theorem lipschitz (n : ℕ) : Regular (score n) :=
  FairLCS.lipschitz n

theorem adjacent (n : ℕ) (b : Bool) (u v : Fin n)
    (adj : u.val+1 = v.val ∨ v.val+1 = u.val) :
    Local (score n) (b,u) (b,v) :=
  FairLCS.adjacent n b u v adj

theorem published (n : ℕ) : variance (score n) ≤ (n:ℝ)/4 :=
  FairLCS.published n

theorem improved (n : ℕ) (big : 3 ≤ n) :
    variance (score n) ≤ 37 * n / 160 :=
  FairLCS.improved n big

theorem lengthTwo : variance (score 2) = 23 / 64 :=
  FairLCS.lengthTwo

theorem lengthOne : variance (score 1) = 1/4 :=
  FairLCS.lengthOne

theorem bound (n : ℕ) (big : 2 ≤ n) : variance (score n) ≤ 37 * n / 160 :=
  FairLCS.bound n big

end FairLCSChallenge
