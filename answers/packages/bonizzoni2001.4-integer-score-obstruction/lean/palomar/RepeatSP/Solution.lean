module
public import RepeatSP.Precision
public section

namespace RepeatSPChallenge
open RepeatSP Finset
open scoped Classical

theorem drift {w u : Word} {n : ℕ} (r : Row w n) (s : Row u n) (f : ℕ → ℕ)
    (free : ∀ c, c < n → f c = 0 → r.x c = s.x c) (a b : ℕ) (lo : a ≤ b) (hi : b ≤ n) :
    r.p b + s.p a ≤ r.p a + s.p b + bill f a b :=
  RepeatSP.drift r s f free a b lo hi

theorem hit {w : Word} {n : ℕ} (r : Row w n) (f : ℕ → ℕ) (l b z q : ℕ)
    (start : r.p l ≤ z) (stop : z+q ≤ r.p b) (last : b ≤ n) (left : l ≤ n)
    (low : bill f l b < q) :
    ∃ c, l ≤ c ∧ c < b ∧ z ≤ r.p c ∧ r.p c < z+q ∧ r.x c ≠ 0 ∧ f c = 0 :=
  RepeatSP.hit r f l b z q start stop last left low

theorem synchronize {T : Tags} {w u v y : Word} {n : ℕ}
    (P : Packed T w u) (Q : Packed T v y) (r : Row u n) (s : Row y n) (f : ℕ → ℕ)
    (free : ∀ c, c < n → f c = 0 → r.x c = s.x c)
    (j l b : ℕ) (hj : j ≤ T.copies) (start : r.p l = P.start j)
    (finish : r.p b = P.start j + span T)
    (last : b ≤ n) (left : l ≤ n) (small : bill f l b < T.q)
    (a : ℕ) (al : l ≤ a) (ab : a < b)
    (low : P.start j + 11*T.q ≤ r.p a) (high : r.p a < P.start j + slab T)
    (nz : r.x a ≠ 0) (z : f a = 0) :
    Q.start j ≤ s.p a ∧ s.p a < Q.start j + slab T ∧
    ∀ c, l ≤ c → c < b → P.start j + stop T + 5*T.q ≤ r.p c →
      r.p c < P.start j + stop T + 6*T.q →
      Q.start j + stop T ≤ s.p c ∧ s.p c < Q.start j + span T :=
  RepeatSP.synchronize P Q r s f free j l b hj start finish last left small a al ab low high nz z

theorem project {w u : Word} {n : ℕ} {T : Tags} (P : Packed T w u)
    (r : Row u n) (j : ℕ) (hj : j < T.copies) (a b : ℕ) (ab : a ≤ b) (last : b ≤ n)
    (start : P.start j + stop T ≤ r.p a) (left : r.p a < P.start j + span T)
    (right : P.start (j+1) ≤ r.p b) (finish : r.p b < P.start (j+1) + slab T) :
    ∃ s : Row w (b-a), ∀ c, s.x c = erase (r.x (a+c)) :=
  RepeatSP.project P r j hj a b ab last start left right finish

theorem extract {I : Type} [Fintype I] {w u : I → Word} {n : ℕ} {T : Tags}
    (d : Cost) (metric : GuardMetric d) (P : ∀ i, Packed T (w i) (u i))
    (A : ∀ i, Row (u i) n) (v : ℕ) (opt : floorCost d w v)
    (j : ℕ) (hj : j < T.copies) (a b : ℕ) (ab : a ≤ b) (last : b ≤ n)
    (ends : ∀ i, (P i).start j + stop T ≤ (A i).p a ∧
      (A i).p a < (P i).start j + span T ∧ (P i).start (j+1) ≤ (A i).p b ∧
      (A i).p b < (P i).start (j+1) + slab T) :
    v ≤ bill (fun c => column d (fun i => (A i).x c)) a b :=
  RepeatSP.extract d metric P A v opt j hj a b ab last ends

theorem repeatLower {I : Type} [Fintype I] {w u : I → Word} {T : Tags}
    (d : Cost) (metric : GuardMetric d) (P : ∀ i, Packed T (w i) (u i))
    (x : I) (v : ℕ) (opt : floorCost d w v) (q : 2*v ≤ T.q) :
    floorCost d u (T.copies * v) :=
  RepeatSP.repeatLower d metric P x v opt q

theorem repeatUpper {I : Type} [Fintype I] {w u : I → Word} {T : Tags}
    (d : Cost) (zero : ∀ x, d x x = 0) (P : ∀ i, Packed T (w i) (u i))
    (x : I) {n : ℕ} (A : ∀ i, Row (w i) n) :
    ∃ (m : ℕ) (B : ∀ i, Row (u i) m), total d B = T.copies * total d A :=
  RepeatSP.repeatUpper d zero P x A

theorem averagePair {I J : Type} [Fintype I] [Fintype J] (i j : I) (ne : i ≠ j)
    (cost : J → J → ℕ) :
    Fintype.card J * (Fintype.card J * ∑ s : I → J, cost (s i) (s j)) =
      Fintype.card (I → J) * ∑ a, ∑ b, cost a b :=
  RepeatSP.averagePair i j ne cost

theorem copyLower {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (d : Cost) (zero : ∀ x, d x x = 0) (w : I → Word)
    (v : ℕ) (opt : floorCost d w v) :
    floorCost d (fun z : I × J => w z.1) (Fintype.card J * Fintype.card J * v) :=
  RepeatSP.copyLower (J := J) d zero w v opt

theorem copyUpper {I : Type} [Fintype I] (J : Type) [Fintype J]
    (d : Cost) {w : I → Word} {n : ℕ} (A : ∀ i, Row (w i) n) :
    total d (w := fun z : I × J => w z.1) (fun z => A z.1) =
      Fintype.card J * Fintype.card J * total d A :=
  RepeatSP.copyUpper J d A

theorem amplify {I : Type} [Fintype I] (d : Cost) (metric : GuardMetric d)
    (T : Tags) (w : I → Word) (small : ∀ i, (w i).len ≤ T.q)
    (letters : ∀ i z, z < (w i).len → (w i).letter z ≠ 1) (x : I)
    (n : ℕ) (A : ∀ i, Row (w i) n) (opt : floorCost d w (total d A))
    (q : 2 * total d A ≤ T.q) :
    floorCost d (fun i => coded T (w i)) (T.copies * total d A) ∧
      ∃ (m : ℕ) (B : ∀ i, Row (coded T (w i)) m), total d B = T.copies * total d A :=
  RepeatSP.amplify d metric T w small letters x n A opt q

theorem upper {I : Type} [Fintype I] (d : Cost) (D : ℕ) (bounded : ∀ a b, d a b ≤ D)
    (w : I → Word) (L : ℕ) (h : ∀ i, (w i).len ≤ L)
    (v : ℕ) (opt : floorCost d w v) : v ≤ L * (Fintype.card I * (Fintype.card I * D)) :=
  RepeatSP.upper d D bounded w L h v opt

theorem exactAt (a v U : ℕ) (feasible : v ≤ a) (bound : v ≤ U)
    (approx : (U+1)*a ≤ (U+2)*v) : a = v :=
  RepeatSP.exactAt a v U feasible bound approx

theorem recover (a v r : ℕ)
    (feasible : r*v ≤ a) (err : a < r*v + r) : a / r = v :=
  RepeatSP.recover a v r feasible err

theorem gap (a v r : ℕ) (pos : 0 < r)
    (feasible : r*v ≤ a) (err : a < r*v + r) (b : ℕ) :
    a < r*(b+1) ↔ v ≤ b :=
  RepeatSP.gap a v r pos feasible err b

theorem size (T : Tags) (w : Word) (small : w.len ≤ T.q) :
    (coded T w).len ≤ (T.copies+1) * ((T.len+2)*12+1) * T.q :=
  RepeatSP.size T w small

theorem indices (t l q : ℕ) (len : 0 < l) (pos : 0 < q) (enough : t+1 ≤ 2^l) :
    ∃ T : Tags, T.copies = t ∧ T.len = l ∧ T.q = q ∧ ∀ j b, T.bit j b ∈ ({2,3} : Finset ℕ) :=
  RepeatSP.indices t l q len pos enough

theorem unitGuard : GuardMetric (fun x y => if x = y then 0 else 1) :=
  RepeatSP.unitGuard

end RepeatSPChallenge
