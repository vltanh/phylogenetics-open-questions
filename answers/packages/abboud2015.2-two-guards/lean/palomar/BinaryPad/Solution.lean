module
public import BinaryPad.Results
public section

namespace BinaryPadChallenge
open BinaryPad Finset BinaryPad.Letter
open scoped Classical

theorem exists_tight (k : ℕ) (hk : 3 ≤ k) : ∃ f : Frame k, Tight f ∧ ∀ i, 1 < f.a i :=
  BinaryPad.exists_tight k hk

theorem one_slot {k : ℕ} (f : Frame k) (t : Tight f) (i : Fin k) :
    ∃ b : Fin k → ℕ, (∑ j, b j) = f.L - f.v i + 1 ∧
    (∀ j, f.L - f.v i ≤ f.a j * b j) ∧
    ∀ j, f.a i * b j = (f.a i-1) * f.v j + (if j = i then 1 else 0) :=
  BinaryPad.one_slot f t i

theorem tape_upper {k : ℕ} (f : Frame k) (t : Tight f) (w : Word) (x : Fin k → ℕ)
    (h : ∀ i, w.Sublist (tape (f.a i) (x i))) : w.length ≤ ∑ i, x i :=
  BinaryPad.tape_upper f t w x h

theorem allocation {k : ℕ} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (T : ℕ) (x : Fin k → ℕ) (h : (∑ i, (f.a i-1)*x i) ≤ T) :
    Room f (fun j => T*f.v j + x j) :=
  BinaryPad.allocation f t ok T x h

theorem reserve {a B D P Q : ℕ} {x y : Word} {l : List Word}
    {all ws : List Word} (b : Bits x) (e : Bits y)
    (c : ∀ w ∈ l, Clean w) (u : ∀ w ∈ l, w ∈ all) (m : ∀ w ∈ ws, Clean w)
    (h : (x ++ thin ws ++ y).Sublist (guarded a D B P Q l)) :
    ∃ n, (x ++ y).Sublist (tape a n) ∧
      n + D * cost all ws ≤ P + D*l.length + Q :=
  BinaryPad.reserve b e c u m h

theorem extract {a B D : ℕ} {x : Word} {l : List Word} (ok : ∀ w ∈ l, Clean w ∧ w.length ≤ D) (h : x.Sublist (row a 0 B l)) :
    ∃ ws : List Word, ∃ U : ℕ, U + ws.length = l.length ∧ (thin ws).Sublist x ∧
      (∀ u ∈ ws, Clean u ∧ u.length ≤ D ∧ fits l u) ∧
      x.length ≤ (B+D)*U + 2*B*ws.length + mass ws :=
  BinaryPad.extract ok h

theorem selection {k : ℕ} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (D B T N e : ℕ) (ls : Fin k → List Word) (hk : 0 < k)
    (room : reserveSize f D N ≤ T) (big : (k+1)*D ≤ B)
    (len : ∀ i, (ls i).length = N) (payload : ∀ i, ∀ w ∈ ls i, Clean w ∧ w.length ≤ D)
    (base : Word) (size : base.length = e) (common : ∀ i, ∀ z ∈ ls i, base.Sublist z) :
    beats (instanceRow f D B T (cycleRows ls)) (scoreBase f D B T N e (slack N)) ↔
      ¬ Lonely ls e :=
  BinaryPad.selection f t ok D B T N e ls hk room big len payload base size common

theorem code_upper {α : Type} {k : ℕ} (hk : 0 < k) (M : ℕ) (l : List α)
    (p : Fin k → α → Prop) (bound : l.length ≤ M) (x : Word)
    (s : ∀ i, x.Sublist (code M l (p i))) :
    x.length ≤ M*l.length + hits l (fun a => ∀ i, p i a) :=
  BinaryPad.code_upper hk M l p bound x s

theorem column_test {k : ℕ} (l : List ℕ) (x : Fin k → BinaryPad.Vector) :
    let H := hits (cols k l) (fun a => ∀ i, permits i (x i) a)
    H ≤ l.length ∧ (l.length ≤ H ↔ covers l x) :=
  BinaryPad.column_test l x

theorem payload_test (k : ℕ) (hk : 2 ≤ k) (l : List ℕ) (hl : 0 < l.length)
    (x : Fin k → BinaryPad.Vector) :
    beats (fun i => payload l i (x i)) (low k l) ↔ covers l x :=
  BinaryPad.payload_test k hk l hl x

theorem list_test (k : ℕ) (hk : 2 ≤ k) (l : List ℕ) (hl : 0 < l.length)
    (X : Fin k → List BinaryPad.Vector) :
    ¬ Lonely (choiceLists l X) (low k l) ↔ feasible l X :=
  BinaryPad.list_test k hk l hl X

theorem linear_length {k : ℕ} (f : Frame k) (D N : ℕ) (ls : Fin k → List Word)
    (len : ∀ i, (ls i).length = N) (ok : ∀ i, ∀ w ∈ ls i, w.length ≤ D) (i : Fin k) :
    (instanceRow f D ((k+1)*D) (reserveSize f D N) (cycleRows ls) i).length ≤
      factor f i * N * D :=
  BinaryPad.linear_length f D N ls len ok i

theorem equalize_ok {k : ℕ} (r : Fin k → Word) (j : Fin k)
    (big : ∀ i, (r i).length ≤ (r j).length) (free : filler ∉ r j) (s : ℕ) :
    (∀ i, (equalize r (r j).length i).length = (r j).length) ∧
    (beats (equalize r (r j).length) s ↔ beats r s) :=
  BinaryPad.equalize_ok r j big free s

theorem global_test {k : ℕ} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i) (hk : 3 ≤ k)
    (l : List ℕ) (hl : 0 < l.length) (X : Fin k → List BinaryPad.Vector) (N : ℕ)
    (size : ∀ i, (X i).length = N) :
    (beats (strings f l X N) (threshold f l N) ↔ feasible l X) ∧
    (∀ i, (strings f l X N i).length ≤ factor f i * N * maxSize k l) ∧
    (∀ i, Letter.filler ∉ strings f l X N i) :=
  BinaryPad.global_test f t ok hk l hl X N size

theorem equal_test {k : ℕ} {α : Type} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (hk : 3 ≤ k) (l : List ℕ) (hl : 0 < l.length) (choices : Fin k → List α)
    (sat : Fin k → α → ℕ → Prop) (N : ℕ) (size : ∀ i, (choices i).length = N) :
    let v := fun i => (choices i).map (sat i)
    let r := strings f l v N
    ∃ j, (∀ i, (equalize r (r j).length i).length = (r j).length) ∧
      (r j).length ≤ factor f j * N * maxSize k l ∧
      (beats (equalize r (r j).length) (threshold f l N) ↔ grouped l choices sat) :=
  BinaryPad.equal_test f t ok hk l hl choices sat N size

end BinaryPadChallenge
