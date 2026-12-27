module
public import TraceCost.Defs
public section

namespace TraceCostChallenge
open TraceCost Finset
open scoped Classical
variable {α : Type}

theorem lower {A B : List α} {c n : ℕ} (d : Script flat linearFee A B c n) :
    price A.length B.length ≤ c := by
  sorry

theorem attain (A B : List α) :
    ∃ n, Script flat linearFee A B (price A.length B.length) n := by
  sorry

theorem optimum (A B : List α) : Best flat linearFee A B (price A.length B.length) := by
  sorry

theorem forced {w : α → α → ℕ} {fee : ℕ → ℕ} (pos : ∀ k, 0 < k → 0 < fee k)
    {A B : List α} {c n : ℕ} (d : Script w fee A B c n) (zero : c = 0) :
    n = A.length ∧ n = B.length := by
  sorry

theorem obstruction {A B : List α} (eq : A.length = B.length) {c n : ℕ}
    (d : Script flat linearFee A B c n) (minimal : Best flat linearFee A B c) :
    c = 0 ∧ n = A.length := by
  sorry

theorem no_constant (α : Type) (a : α) (C : ℕ) :
    ∃ A B : List α, Best flat linearFee A B 0 ∧
      ∀ n, Script flat linearFee A B 0 n → C < n := by
  sorry

theorem same (A : List α) : Script unequal opening A A 0 A.length := by
  sorry

theorem zero_iff {A B : List α} {c n : ℕ} (d : Script unequal opening A B c n)
    (z : c = 0) : A = B := by
  sorry

theorem one_gap {A B : List α} {c n : ℕ} (d : Script unequal opening A B c n)
    (h : c = 1) :
    (missingBlock A B ∨ missingBlock B A) ∧ n = min A.length B.length + 1 := by
  sorry

theorem prepend (P : List α) {A B : List α} {c n : ℕ} (d : Script unequal opening A B c n) :
    Script unequal opening (P++A) (P++B) c (n+P.length) := by
  sorry

theorem deliver {A B : List α} (h : missingBlock A B ∨ missingBlock B A) :
    ∃ n, Script unequal opening A B 1 n := by
  sorry

theorem classified (A B : List α) : Best unequal opening A B (gapScore A B) := by
  sorry

theorem shorter {A B : List α} (d : missingBlock A B) : B.length < A.length := by
  sorry

theorem test {A B : List α} {l r : ℕ}
    (left : longest (common A B) l) (right : longest (tailCommon A B) r) :
    missingBlock A B ↔ B.length < A.length ∧ B.length ≤ l+r := by
  sorry

theorem scan {A B : List α} {l r : ℕ}
    (left : longest (common A B) l) (right : longest (tailCommon A B) r)
    (order : B.length ≤ A.length) :
    Best unequal opening A B
      (if A.length = B.length then (if l = B.length then 0 else 2)
        else if B.length ≤ l+r then 1 else 2) := by
  sorry

theorem overhead {k : ℕ} (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  sorry

theorem separation {k C : ℕ} (hk : 4 ≤ k) (big : 3*C < k) :
    C*(2^k/k + k + 1) < 2^k := by
  sorry

theorem positiveScore (a : α) (B : List α) :
    Best unequal opening (a::B) B 1 ∧
    ∀ w, Script unequal opening (a::B) B 1 w → w = B.length+1 := by
  sorry

theorem packed (a : α) {k C : ℕ} (hk : 4 ≤ k) (big : 3*C < k) :
    ∃ A B : List α, A.length = 2^k+1 ∧ B.length = 2^k ∧ Best unequal opening A B 1 ∧
      ∀ w, Script unequal opening A B 1 w → C*(2^k/k+k+1) < w := by
  sorry

theorem half {m : ℕ} (h : 2 ≤ m) :
    3*(m/2) ≤ 2*m ∧ 3*(m-m/2) ≤ 2*m := by
  sorry

theorem area {m n x y : ℕ} (h : 2 ≤ m) (cut : x+y=n) :
    3*((m/2)*x + (m-m/2)*y) ≤ 2*(m*n) := by
  sorry

theorem work {m n a : ℕ} (tree : Rectangle m n a) : a ≤ 3*(m*n) := by
  sorry

theorem frontier {b : Bool} {w s : ℕ} (q : Pending b w s) :
    s ≤ 2*w + (if b then 1 else 0) := by
  sorry

theorem space {b : Bool} {w s n : ℕ} (q : Pending b w s) (budget : w ≤ n) :
    s ≤ 2*n+1 := by
  sorry

theorem vertex {P I : Type} (cost : P → ℕ) (left right : I → ℕ)
    (join : I → P) (tight : ∀ i, cost (join i) = left i + right i)
    (cross : ∀ p, ∃ i, left i + right i ≤ cost p)
    (best : I) (least : ∀ i, left best + right best ≤ left i + right i) :
    ∀ p, cost (join best) ≤ cost p := by
  sorry

theorem wave {s l f b x y : ℕ}
    (front : 3*f ≤ 2*s) (back : 3*b ≤ 2*s) (sizes : x+y≤l) :
    s*l + 3*(f*x) + 3*(b*y) ≤ 3*(s*l) := by
  sorry

theorem balance {s p f b : ℕ}
    (cut : f+b ≤ s+p) (front : f ≤ b+p) (back : b ≤ f+p) (large : 6*p ≤ s) :
    3*f ≤ 2*s ∧ 3*b ≤ 2*s := by
  sorry

theorem profiles (g : ℕ → ℕ) (cost : ∀ d, 2^(d+1)+2*g d ≤ g (d+1)) (d : ℕ) :
    d*2^d ≤ g d := by
  sorry

theorem positive {α : Type} {a b : α} (ne : a ≠ b) (P S : List α) {c n : ℕ}
    (d : Script unequal opening (P++a::S) (P++b::S) c n) : 0 < c := by
  sorry

end TraceCostChallenge
